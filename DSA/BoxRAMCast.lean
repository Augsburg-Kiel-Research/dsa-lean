/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMAggregate
public import DSA.ExactRAMTerm

@[expose] public section

/-!
# Calling a twelve-register program from the array language

Input and output are contiguous slices of the caller's memory.
Temporary cells of the callee use the even offsets from the end of
the caller's workspace. The odd offsets are a log of physical
addresses to clear before returning. This permits unbounded sparse
addresses, and even repeated writes are charged to the source code.
-/
namespace DSA.RAM.Embed
open Block Exact
open scoped DSA.RAM.Block
abbrev Source := Frame 12
abbrev Target := Frame 32
abbrev SrcReg := Fin 12
abbrev DstReg := Fin 32
variable {B a b n k j : ℕ} {I J : Input} {s u v : Source} {t w : Target} {m : Mem}
   {ls : List ℕ} {x : ℤ} {r p : SrcReg}

def dst (r : SrcReg) : DstReg := ⟨r.val,by omega⟩

/-- Caller memory cells 12–15 supply the workspace boundary, length
of the input array and addresses of the two arrays. -/
structure Layout (B : ℕ) (I : Input) (m : Mem) : Prop where
  size : m 13 = I.size
  enough : 16 ≤ m 12
  top : m 12 ≤ B
  range : m 14 + I.size ≤ m 15
  payload : ∀ i (h : i < I.size), (m (m 14+i):ℤ) = I[i]
  free : ∀ i, m 12 ≤ i → m i = 0

def cell (m : Mem) (i : ℕ) := m 12 + i + i
def slot (m : Mem) (i : ℕ) := m 12 + 1 + (i+i)
def next (m : Mem) (s : Source) := m 15 + s.out.length

theorem cell_short (h : Layout B I m) (i : ℕ) :
    bits (cell m i) ≤ span B + 2*bits i := by
  have := short h.top
  have := Exact.sum (m 12) i
  have := Exact.sum (m 12+i) i
  unfold cell
  omega

theorem slot_short (h : Layout B I m) (hi : j ≤ B) :
    bits (slot m j) ≤ 5*span B := by
  have := short h.top
  have := short hi
  have := Exact.sum (m 12) 1
  have := Exact.sum j j
  have := Exact.sum (m 12+1) (j+j)
  have := span_pos B
  rw [show bits (1:ℕ) = 2 from rfl] at *
  unfold slot
  omega

def stack (m : Mem) : List ℕ → ℕ → ℤ
  | [], _ => 0
  | j::ls, i => if i = ls.length then (cell m j:ℤ) else stack m ls i

def filled (m : Mem) : List ℤ → ℕ → ℤ
  | [], i => m i
  | x::xs, i => if i = m 15+xs.length then x else filled m xs i

theorem filled_outside {xs : List ℤ} (h : j < m 15 ∨ m 15 + xs.length ≤ j) :
    filled m xs j = m j := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at h
    rw [filled,ite_eq_right (by omega),ih (by omega)]

theorem filled_inside (m : Mem) {xs : List ℤ} (i : ℕ) (h : i < xs.reverse.length) :
    filled m xs (m 15+i) = xs.reverse[i] := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.reverse_cons] at h ⊢
    rw [filled]
    by_cases hi : i < xs.reverse.length
    · have hne : m 15+i ≠ m 15+xs.length := by rw [List.length_reverse] at hi;omega
      rw [ite_eq_right hne,List.getElem_append_left hi,ih hi]
    · rw [List.getElem_append_right (by omega)]
      have he : i = xs.length := by simp at h hi;omega
      simp [he]

structure Memory (m : Mem) (s : Source) (ls : List ℕ) (t : Target) : Prop where
  saved : ∀ i, i < m 12 → t.mem i = filled m s.out i
  temp : ∀ i, t.mem (cell m i) = s.mem i
  clear : ∀ i, i ∉ ls → s.mem i = 0
  log : ∀ i, t.mem (slot m i) = stack m ls i

structure Fixed (m : Mem) (t : Target) : Prop where
  start : t.reg 12 = m 12
  size : t.reg 13 = m 13
  input : t.reg 14 = m 14
  bottom : t.reg 17 = slot m 0
  zero : t.reg 19 = 0
  one : t.reg 20 = 1
  two : t.reg 21 = 2

structure Holds (m : Mem) (s : Source) (ls : List ℕ) (t : Target) : Prop
    extends Fixed m t, Memory m s ls t where
  reg : ∀ r, t.reg (dst r) = s.reg r
  output : t.reg 15 = next m s
  cursor : t.reg 18 = slot m ls.length

theorem dst_inj : Function.Injective dst := by
  intro i j h
  exact Fin.ext (congrArg (fun r : DstReg => r.val) h)

theorem Holds.put (h : Holds m s ls t) (r : SrcReg) (x : ℤ) :
    Holds m (s.put r x) ls (t.put (dst r) x) := by
  have hr (q : DstReg) (hq : 12 ≤ q.val) : (t.put (dst r) x).reg q = t.reg q :=
    Function.update_of_ne (show q ≠ dst r by unfold dst;intro he;have := congrArg Fin.val he;dsimp at this;omega) _ _
  refine ⟨⟨(hr 12 (by decide)).trans h.start,(hr 13 (by decide)).trans h.size,
    (hr 14 (by decide)).trans h.input,(hr 17 (by decide)).trans h.bottom,
    (hr 19 (by decide)).trans h.zero,(hr 20 (by decide)).trans h.one,
    (hr 21 (by decide)).trans h.two⟩,⟨h.saved,h.temp,h.clear,h.log⟩,?_,
    (hr 15 (by decide)).trans h.output,(hr 18 (by decide)).trans h.cursor⟩
  intro p
  by_cases hp : p = r
  · simp [Frame.put,hp]
  · simp [Frame.put,hp,show dst p ≠ dst r from fun e => hp (dst_inj e),h.reg]

theorem Holds.scratch (h : Holds m s ls t) (x : ℤ) : Holds m s ls (t.put 22 x) := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,⟨h.saved,h.temp,h.clear,h.log⟩,?_,?_,?_⟩
  · exact h.start
  · exact h.size
  · exact h.input
  · exact h.bottom
  · exact h.zero
  · exact h.one
  · exact h.two
  · intro r
    have hr : dst r ≠ 22 := by
      intro he
      have hh := congrArg Fin.val he
      change r.val = 22 at hh
      omega
    exact (Function.update_of_ne hr _ _).trans (h.reg _)
  · exact h.output
  · exact h.cursor

end DSA.RAM.Embed
