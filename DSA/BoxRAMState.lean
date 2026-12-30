/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMTrace

@[expose] public section

/-!
# State for the RAM implementation of the two cursors

Registers 3 and 4 hold the two end addresses. Registers 5 and 6
hold the two next addresses. Swapping both pairs alternates the
orders. Registers 7 and 8 count rounds and register 9 counts down
the remaining places in the current strip. Memory at a label is
zero while live and one after extraction.
-/
namespace DSA.RAM.Strips
open Block Box.Fast
open scoped DSA.RAM.Block
variable {k n d i j a b W : ℕ} {xs ys zs : List ℕ} {p q : ℕ → Bool}

abbrev Store := Frame 12
abbrev Cmd := Block 12
abbrev Reg := Fin 12

def width (W : ℕ) := bits W + 2
def tick (W : ℕ) := 64*width W
def flag (p : ℕ → Bool) (i : ℕ) : ℤ := if p i then 0 else 1

def Stream (I : Input) : ℕ → List ℕ → Prop
  | _, [] => True
  | a, i::xs => (∃ h : a < I.size, I[a] = (i:ℤ)) ∧ Stream I (a+1) xs

structure Lane (I : Input) (W : ℕ) (xs : List ℕ) (lo hi : ℤ) : Prop where
  loc : ∃ a : ℕ, lo = a ∧ hi = (a+xs.length:ℕ) ∧ a+xs.length ≤ W ∧ Stream I a xs
  nodup : xs.Nodup
  bound : ∀ i ∈ xs, i ≤ W

structure Core (I : Input) (W k n d : ℕ) (p : ℕ → Bool) (xs ys : List ℕ) (s : Store) : Prop where
  zero : s.reg 0 = 0
  one : s.reg 1 = 1
  chunk : s.reg 2 = k
  first : Lane I W xs (s.reg 5) (s.reg 3)
  other : Lane I W ys (s.reg 6) (s.reg 4)
  phase : s.reg 7 = d
  limit : s.reg 8 = n
  table : ∀ i, s.mem i = flag p i
  small : k ≤ W
  short : n ≤ W
  stage : d ≤ n

variable {I : Input} {s t : Store}

theorem narrow (h : i ≤ W) : bits i ≤ width W := by
  unfold width
  have hh : bits i ≤ bits W := by
    simpa only [bits,Int.natAbs_natCast] using Nat.succ_le_succ (Nat.size_le_size h)
  omega

theorem two (W : ℕ) : 2 ≤ width W := by unfold width;omega

theorem flag_cost (p : ℕ → Bool) (i : ℕ) : bits (flag p i) ≤ 2 := by
  unfold flag
  split <;> decide

theorem Lane.cost {lo hi : ℤ} (h : Lane I W xs lo hi) :
    bits lo ≤ width W ∧ bits hi ≤ width W := by
  obtain ⟨a,rfl,rfl,ha,_⟩ := h.loc
  exact ⟨narrow (by omega),narrow ha⟩

theorem Lane.empty {lo hi : ℤ} (h : Lane I W [] lo hi) : lo = hi := by
  obtain ⟨a,rfl,rfl,_,_⟩ := h.loc
  rfl

theorem Core.frame (h : Core I W k n d p xs ys s)
    (hr : ∀ i : Reg, i.val < 9 → t.reg i = s.reg i)
    (hm : t.mem = s.mem) : Core I W k n d p xs ys t := by
  refine ⟨(hr 0 (by decide)).trans h.zero,(hr 1 (by decide)).trans h.one,
    (hr 2 (by decide)).trans h.chunk,?_,?_,(hr 7 (by decide)).trans h.phase,
    (hr 8 (by decide)).trans h.limit,?_,h.small,h.short,h.stage⟩
  · rw [hr 5 (by decide),hr 3 (by decide)]
    exact h.first
  · rw [hr 6 (by decide),hr 4 (by decide)]
    exact h.other
  · intro j
    rw [hm,h.table]

theorem Core.put (h : Core I W k n d p xs ys s) (r : Reg) (v : ℤ) (hr : 9 ≤ r.val) :
    Core I W k n d p xs ys (s.put r v) := by
  refine h.frame ?_ rfl
  intro i hi
  exact Function.update_of_ne (show i ≠ r by rintro rfl;omega) _ _

theorem Core.mark (h : Core I W k n d p xs ys s) (i : ℕ) :
    Core I W k n d (Function.update p i false) xs ys (s.write i 1) := by
  refine ⟨h.zero,h.one,h.chunk,h.first,h.other,h.phase,h.limit,?_,h.small,h.short,h.stage⟩
  intro j
  by_cases he : j = i
  · simp [Frame.write,he,flag]
  · simp [Frame.write,he,h.table,flag]

theorem Core.send (h : Core I W k n d p xs ys s) (v : ℤ) :
    Core I W k n d p xs ys (s.send v) :=
  ⟨h.zero,h.one,h.chunk,h.first,h.other,h.phase,h.limit,h.table,h.small,h.short,h.stage⟩

theorem inc_price (h : i+1 ≤ W) : price .add i 1 ≤ 3*width W := by
  have he : evaluateInt .add i 1 = (i+1:ℕ) := by simp [evaluateInt]
  rw [price,he,show bits 1 = 2 from rfl]
  dsimp only
  have := narrow (i:=i) (W:=W) (by omega)
  have := narrow h
  have := two W
  omega

theorem dec_price (h : i+1 ≤ W) : price .sub (i+1:ℕ) 1 ≤ 3*width W := by
  have he : evaluateInt .sub (i+1:ℕ) 1 = i := by simp [evaluateInt]
  rw [price,he,show bits 1 = 2 from rfl]
  dsimp only
  have := narrow (i:=i) (W:=W) (by omega)
  have := narrow h
  have := two W
  omega

end DSA.RAM.Strips
