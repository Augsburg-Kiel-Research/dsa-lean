/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMSearch

@[expose] public section

/-!
# Recording one arrival in the row table

The stop is stored at the least available row index. The index is
also sent to the output, in the same order as the arrivals.
-/
namespace DSA.RAM.Rows
open Block Finset
open Box (here)
open Box.Algorithm
open Strips (width narrow two)
open Recover (Store Cmd Reg Base get got get_spec)
open scoped DSA.RAM.Block
variable {n a e j W u k i : ℕ} {l r c m : ℕ → ℕ} {X : Instance ℕ}
    {xs ys zs : List ℕ} {I : Input} {s t : Store} {F G : Finset ℕ}

def chosen (X : Instance ℕ) (F : Finset ℕ) (ys : List ℕ) (i : ℕ) :=
  fresh (busy X F ys.toFinset (paint X F ys) i)

def painted (X : Instance ℕ) (F : Finset ℕ) (ys : List ℕ) :=
  ys.map fun i => (paint X F ys i:ℤ)

theorem paint_cons (X : Instance ℕ) (F : Finset ℕ) (h : i ∉ ys) :
    paint X F (i::ys) = add (paint X F ys) i (chosen X F ys i) := by
  rw [paint,ite_eq_right h]
  rfl

theorem painted_cons (X : Instance ℕ) (F : Finset ℕ) (h : i ∉ ys) :
    painted X F (i::ys) = (chosen X F ys i:ℤ) :: painted X F ys := by
  rw [painted,List.map_cons,paint_cons X F h,painted]
  congr 1
  · simp [add]
  · apply List.map_congr_left
    intro j hj
    have hn : j ≠ i := fun e => h (e ▸ hj)
    simp [add,hn]

structure Saved (X : Instance ℕ) (l : ℕ → ℕ) (W : ℕ) (F : Finset ℕ) (ys : List ℕ)
    (s : Store) : Prop where
  memory : Holds X l W F ys.toFinset (paint X F ys) s.mem
  out : s.out = painted X F ys

theorem chosen_le (X : Instance ℕ) (F : Finset ℕ) (ys : List ℕ) (i : ℕ) :
    chosen X F ys i ≤ F.card + ys.length :=
  fresh_bound.trans (Nat.add_le_add_left (List.toFinset_card_le _) _)

theorem Saved.record (h : Saved X l W F ys s) (hx : Recover.Ranked X l r)
    (hi : i ∉ ys) (hu : later X ys.toFinset i) (hr : r i ≤ W)
    (hm : t.mem = Function.update s.mem (chosen X F ys i) (r i))
    (ho : t.out = (chosen X F ys i:ℤ)::s.out) :
    Saved X l W F (i::ys) t := by
  constructor
  · rw [hm,paint_cons X F hi,List.toFinset_cons]
    exact h.memory.step hx (by simpa using hi) hu hr (fresh_free _)
  · rw [ho,h.out,painted_cons X F hi]

def read : Cmd := get 5 ▷ get 6
def write : Cmd := .atom (.storeInt 7 6) ▷ .atom (.emit 7)
def arrive : Cmd := read ▷ search ▷ write

theorem read_spec (h : Base I n a s) (ha : I.size ≤ W) (hi : l i < W) (hr : r i ≤ W)
    (ht : Strips.Stream I a (Marks.pairs l r (i::xs))) :
    ∃ t, Exec I read s t (16*width W) ∧ Current I n (a+2) (l i) (r i) t ∧
      t.mem = s.mem ∧ t.out = s.out ∧ Strips.Stream I (a+2) (Marks.pairs l r xs) := by
  obtain ⟨⟨h₁,e₁⟩,⟨h₂,e₂⟩,ht⟩ := ht
  obtain ⟨x₁,q₁⟩ := get_spec 5 (by decide) h h₁ e₁ ha hi.le
  obtain ⟨x₂,q₂⟩ := get_spec 6 (by decide) q₁ h₂ e₂ ha hr
  refine ⟨_,(x₁.seq x₂).weaken (by omega),⟨q₂,?_,?_⟩,rfl,rfl,ht⟩ <;>
    simp [got,Frame.put,Function.update]

theorem write_spec (h : Current I n a j k s) (ha : s.reg 7 = u) (hu : u ≤ W) (hk : k ≤ W) :
    ∃ t, Exec I write s t (8*width W) ∧ Base I n a t ∧
      t.mem = Function.update s.mem u (k:ℤ) ∧ t.out = (u:ℤ)::s.out := by
  have he := Exec.store I s 7 6 u ha
  rw [h.stop] at he
  have hf := Exec.emit I (s.write u k) 7
  rw [show (s.write u k).reg 7 = u from ha] at hf
  refine ⟨_,(he.seq hf).weaken ?_,⟨h.zero,h.one,h.addr,h.span,h.size⟩,rfl,rfl⟩
  have := narrow hu
  have := narrow hk
  have := two W
  omega

def charge (W M : ℕ) := 28*width W + (M+2)*(16*width W)

theorem arrive_spec (h : Base I n a s) (hs : Saved X l W F ys s) (hx : Recover.Ranked X l r)
    (ha : I.size ≤ W) (hi : l i < W) (hr : r i ≤ W)
    (ht : Strips.Stream I a (Marks.pairs l r (i::xs))) (hd : i ∉ ys)
    (hl : later X ys.toFinset i) (hc : F.card + ys.length ≤ u) (hu : u ≤ W) :
    ∃ t, Exec I arrive s t (24*width W + (u+2)*(16*width W)) ∧ Base I n (a+2) t ∧
      Saved X l W F (i::ys) t ∧ Strips.Stream I (a+2) (Marks.pairs l r xs) := by
  obtain ⟨x,he,hx',hm,ho,ht'⟩ := read_spec h ha hi hr ht
  let G := busy X F ys.toFinset (paint X F ys) i
  have hf : fresh G ≤ u := (chosen_le _ _ _ _).trans hc
  have hb (j : ℕ) : bits (x.mem j) ≤ width W := by
    obtain ⟨z,hz,hz'⟩ := hs.memory.bounded j
    rw [hm,hz]
    exact narrow hz'
  have hg (j : ℕ) : (l i:ℤ) < x.mem j ↔ j ∈ G := by
    rw [hm]
    exact hs.memory.exact_at _ hi hl j
  obtain ⟨y,h₁,hy,hy',hm',ho'⟩ := search_spec hx' hi.le (hf.trans hu) hb hg
  obtain ⟨t,h₂,ht'',hm'',ho''⟩ := write_spec hy hy' (hf.trans hu) hr
  refine ⟨t,(he.seq (h₁.seq h₂)).weaken ?_,ht'',hs.record hx hd hl hr ?_ ?_,ht'⟩
  · have := Nat.mul_le_mul_right (16*width W) (Nat.add_le_add_right hf 2)
    omega
  · rw [hm'',hm',hm];rfl
  · rw [ho'',ho',ho];rfl

end DSA.RAM.Rows
