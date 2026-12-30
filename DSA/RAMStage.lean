/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMLadder

@[expose] public section

namespace DSA.RAM.Network
variable {α : Type} {v : α → ℚ} {x y z : ℕ → α} {b d k m : ℕ}

/-! Memory addresses of a compare-and-exchange pass. A block has
size 2*h. The first pass has stride h and compares its two halves.
Further passes skip the two exterior groups of d records. -/

variable {h i j n : ℕ}

def Left (h d i : ℕ) :=
  if d = h then i%(2*d) < d else d ≤ i%(2*d) ∧ i%(2*h)+d < 2*h

instance (h d i : ℕ) : Decidable (Left h d i) := by
  unfold Left
  split <;> infer_instance

theorem mod_upper (hl : i%(2*d) < d) : (i+d)%(2*d) = i%(2*d)+d := by
  rw [← Nat.mod_add_mod i (2*d) d,Nat.mod_eq_of_lt (by omega)]

theorem mod_lower (hd : 0 < d) (hl : d ≤ i%(2*d)) : (i+d)%(2*d) = i%(2*d)-d := by
  have hh := Nat.mod_lt i (show 0 < 2*d by omega)
  rw [← Nat.mod_add_mod i (2*d) d,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem Left.next (hd : 0 < d) (hi : Left h d i) : ¬ Left h d (i+d) := by
  unfold Left at *
  split at hi <;> rename_i hh
  · rw [ite_eq_left hh,mod_upper hi]
    omega
  · rw [ite_eq_right hh,mod_lower hd hi.1]
    have := Nat.mod_lt i (show 0 < 2*d by omega)
    omega

theorem Left.inside (_hd : 0 < d) (hi : Left h d i) : i%(2*h)+d < 2*h := by
  unfold Left at hi
  split at hi
  · subst h
    omega
  · exact hi.2

theorem Left.bound (hd : 0 < d) (hi : Left h d i) (hs : 2*h ∣ n) (hn : i < n) :
    i+d < n := by
  have ht := hi.inside hd
  have hp : 0 < 2*h := by omega
  obtain ⟨q,rfl⟩ := hs
  have hm : i/(2*h) < q := (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [Nat.mul_comm])
  have he := Nat.mul_le_mul_left (2*h) (show i/(2*h)+1 ≤ q from hm)
  rw [Nat.mul_add,Nat.mul_one] at he
  have := Nat.mod_add_div i (2*h)
  omega

def Stage (v : α → ℚ) (n h d : ℕ) (x y : ℕ → α) :=
  (∀ i < n, Left h d i →
    (y i,y (i+d)) = if d = h then cmp v (x i) (x (i+d)) else cmp v (x (i+d)) (x i)) ∧
  ∀ i < n, ¬Left h d i → (∀ j, j+d = i → ¬Left h d j) → y i = x i

theorem mod_offset (p r : ℕ) (_hp : 0 < p) (hr : r < p) (hb : p ∣ b) :
    (b+r)%p = r := by
  rw [Nat.add_comm]
  obtain ⟨j,rfl⟩ := hb
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]

theorem Stage.pairs (hs : Stage v n d d x y) (hd : 0 < d) (hb : 2*d ∣ b)
    (hn : b+2*d ≤ n) (r : ℕ) (hr : r < d) : Pairs v (b+r) d 1 x y := by
  intro j hj
  have hi : Left d d (b+r) := by
    rw [Left,ite_eq_left rfl,mod_offset _ _ (by omega) (by omega) hb]
    exact hr
  simpa only [show j = 0 by omega,zero_mul,add_zero,↓reduceIte] using
    hs.1 (b+r) (by omega) hi

end DSA.RAM.Network
