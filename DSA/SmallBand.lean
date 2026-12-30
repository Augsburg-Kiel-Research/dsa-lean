/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallLift

@[expose] public section

/-!
# Error terms for one denominator

The additive bound on each band is linear in its branching factor.
The potential pays for all dyadic carries as well as a terminal step
of arbitrary arity a.
-/
namespace DSA.Box.Fine
open Algorithm (Trays Good sing)

def factor (p : ℕ) : ℚ := 1 + 2 / (p : ℚ)
def rate (p : ℕ) : ℚ := 1 + 12 / (p : ℚ)
def Near (p : ℕ) (u x : ℚ) : Prop := x ≤ u ∧ u ≤ factor p * x

variable {ι : Type} {X : Instance ι} {p a b : ℕ} {u : ℚ} {xs : List ι}

theorem singles_spec (hm : ∀ i ∈ xs, Near p u (X.height i)) :
    Good X u xs (sing xs) ∧
    ∀ t, charge X u (singles xs) t ≤ factor p * amount X xs t := by
  constructor
  · constructor
    · have hfl : (singles xs).flatten = xs := by
        clear hm
        induction xs with
        | nil => rfl
        | cons i l ih => simp [singles] at ih ⊢; exact ih
      change (singles xs).flatten.Perm xs
      rw [hfl]
    · intro l hl
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
      simp
    · intro l hl
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
      refine ⟨by simp [sing],?_,?_⟩
      · simpa [sing] using (hm i hi).1
      · simp
  · intro t
    induction xs with
    | nil => simp [singles, charge, amount]
    | cons i l ih =>
      have hround := (hm i (by simp)).2
      have ih' := ih (fun j hj => hm j (List.mem_cons_of_mem _ hj))
      have he : singles (i :: l) = [[i]] ++ singles l := rfl
      rw [he,charge_append]
      have hsingle : charge X u [[i]] t ≤
          factor p * (if X.Active i t then X.height i else 0) := by
        by_cases ha : X.Active i t
        · have hh := hull_contains X (xs := [i]) (by simp) ha
          simpa [charge,units,hh,ha] using hround
        · have hh : hull X t [i] ≠ true := by simpa [hull_iff,Instance.Active] using ha
          simp [charge,units,hh,ha]
      simpa only [amount,List.map_cons,List.sum_cons,mul_add] using add_le_add hsingle ih'


theorem amp_factor (hp : 8 ≤ p) (j : ℕ) : amp p j * factor p ≤ rate p := by
  have hpp : 0 < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
  rw [factor,mul_add,mul_one]
  refine (add_le_add (amp_le p j) (mul_le_mul_of_nonneg_right (amp_two hp j)
    (show (0:ℚ) ≤ 2 / p by positivity))).trans ?_
  unfold rate
  field_simp
  linarith

theorem loss_bound (hb : b ≤ 4*p) (j : ℕ) :
    loss b (accuracy p j) ≤ 672*b*p*(p.log2+1)*(j+1)^8 := by
  calc
    _ = 24 * b * accuracy p j * levels (b*accuracy p j*accuracy p j) := by
      unfold loss cap allowance
      ring
    _ ≤ 24 * b * accuracy p j * (28*(p.log2+1)*(j+1)) :=
      Nat.mul_le_mul_left _ (Sharp.levels_bound hb j)
    _ = 672*b*p*(p.log2+1)*(j+1)^3 := by unfold accuracy; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))

def reserveTail (p a : ℕ) (u : ℚ) (j : ℕ) :=
  2688*u*(a:ℚ)*p*((p.log2:ℚ)+1)*(tailPoly j / 2^j)

theorem tail_nonneg (hu : 0 ≤ u) (p a j : ℕ) : 0 ≤ reserveTail p a u j := by
  unfold reserveTail tailPoly
  positivity

theorem tail_identity (p a : ℕ) (u : ℚ) (j : ℕ) :
    reserveTail p a u (j+1) + 2688 * (a:ℚ) * p * ((p.log2:ℚ)+1) * ((j:ℚ)+1)^8 * (u / 2^j) =
      reserveTail p a u j := by
  unfold reserveTail
  rw [Nat.cast_add,Nat.cast_one,pow_succ]
  have hstep : tailPoly ((j:ℚ)+1) = 2*tailPoly j - 2*((j:ℚ)+1)^8 := by
    linarith [tail_step j]
  rw [hstep]
  ring

theorem tail_loss (hp : 8 ≤ p) (hu : 0 < u) (hb : b ≤ 4*p) (ha : b ≤ 2*a) (j : ℕ) :
    reserveTail p a u (j+1) + amp p j * (loss b (accuracy p j) * (u / 2^j)) ≤ reserveTail p a u j := by
  have hl : (loss b (accuracy p j):ℚ) ≤
      672*(2*a:ℚ)*p*((p.log2:ℚ)+1)*((j:ℚ)+1)^8 := by
    exact_mod_cast (loss_bound hb j).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha))))
  rw [← tail_identity p a u j]
  apply add_le_add_right
  apply (mul_le_mul (amp_two hp j) (mul_le_mul_of_nonneg_right hl (by positivity))
    (by positivity) (by norm_num)).trans
  exact le_of_eq (by ring)

end DSA.Box.Fine
