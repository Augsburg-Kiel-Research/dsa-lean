/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinRaise
public import DSA.JoinStretch

@[expose] public section

/-!
# Reserving distinct selected occurrences for each pair

Group the two copies of every pair by their lifetime. The signed
row sum for a group measures twice the number selected minus its
total number of occurrences. Nonnegative signed sums thus give a
group-preserving injection into the selected units.
-/

namespace DSA.Join.Rows
open Finset Tucker
open scoped Classical

variable {π Γ : Type} [Fintype π]

abbrev Units (π : Type) := π × Fin 2

noncomputable def units (g : π → Γ) (t : Γ) : Finset (Units π) :=
  fiber g t ×ˢ univ

@[simp] theorem mem_units {g : π → Γ} {t : Γ} {i : Units π} :
    i ∈ units g t ↔ g i.1 = t := by simp [units]

theorem units_card (g : π → Γ) (t : Γ) : (units g t).card = (fiber g t).card*2 := by
  simp [units,card_product]

noncomputable def chosen (g : π → Γ) (z : Units π → ℕ) (b : ℕ → Bool) (t : Γ) :=
  (units g t).filter fun i => b (z i) = true

noncomputable def occupancy (g : π → Γ) (z : Units π → ℕ) (t : Γ) (j : ℕ) : ℝ :=
  ∑ i ∈ units g t, if z i = j then 1 else 0

def Generated (n : ℕ) (g : π → Γ) (z : Units π → ℕ) (m : ℕ) :=
  ∃ w : Tucker.Rows m, ∀ t, ∃ a : Coeff m, ∀ j < n, value w a j = occupancy g z t j

variable {g : π → Γ} {z : Units π → ℕ} {n m : ℕ} {b : ℕ → Bool}

theorem one_copy (h : ∀ i j : Units π, g i.1 = g j.1 → z i = z j → i = j)
    (t : Γ) (j : ℕ) :
    occupancy g z t j = if ∃ i ∈ units g t, z i = j then 1 else 0 := by
  unfold occupancy
  split
  · next he =>
    obtain ⟨i,hi,rfl⟩ := he
    rw [sum_eq_single_of_mem i hi]
    · simp
    · intro k hk hn
      simp [show z k ≠ z i from fun e => hn (h _ _ ((mem_units.mp hk).trans
        (mem_units.mp hi).symm) e)]
  · next he =>
    exact sum_eq_zero fun i hi => ite_eq_right (fun hh => he ⟨i,hi,hh⟩)

theorem signed_sum (hz : ∀ i, z i < n) (t : Γ) :
    (∑ j ∈ range n, weight (b j) * occupancy g z t j) =
      2*((chosen g z b t).card : ℝ) - (units g t).card := by
  simp only [occupancy,mul_sum]
  rw [sum_comm]
  have hw (i : Units π) :
      (∑ j ∈ range n, weight (b j) * (if z i = j then 1 else 0)) =
      (if b (z i) = true then (2:ℝ) else 0) - 1 := by
    rw [sum_eq_single_of_mem (z i) (mem_range.mpr (hz i))]
    · cases e : b (z i) <;> norm_num [weight,e]
    · intro j _ hn
      simp [Ne.symm hn]
  simp only [hw,sum_sub_distrib,← sum_filter]
  simp [chosen,mul_comm]

theorem half (hz : ∀ i, z i < n) (t : Γ)
    (hd : 0 ≤ ∑ j ∈ range n, weight (b j) * occupancy g z t j) :
    (fiber g t).card ≤ (chosen g z b t).card := by
  rw [signed_sum hz,units_card,Nat.cast_mul,Nat.cast_ofNat] at hd
  exact_mod_cast (show ((fiber g t).card : ℝ) ≤ (chosen g z b t).card by linarith)

theorem reserve (hh : ∀ t, (fiber g t).card ≤ (chosen g z b t).card) :
    ∃ r : π → Units π, Function.Injective r ∧ (∀ i, g (r i).1 = g i) ∧
        ∀ i, b (z (r i)) = true := by
  have he (t : Γ) : Nonempty (↥(fiber g t) ↪ ↥(chosen g z b t)) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe] using hh t)
  let e (t : Γ) := Classical.choice (he t)
  let r (i : π) := e (g i) ⟨i,by simp⟩
  have hg (i : π) : g (r i).val.1 = g i := mem_units.mp (mem_filter.mp (r i).property).1
  refine ⟨fun i => (r i).val,?_,hg,fun i => (mem_filter.mp (r i).property).2⟩
  intro i j hij
  have ht : g i = g j := (hg i).symm.trans ((congrArg (fun x : Units π => g x.1) hij).trans (hg j))
  have hr (k : π) (t : Γ) (hk : g k = t) :
      (r k).val = (e t ⟨k,mem_fiber.mpr hk⟩).val := by subst t; rfl
  have heq : e (g j) ⟨i,mem_fiber.mpr ht⟩ = e (g j) ⟨j,mem_fiber.mpr rfl⟩ := by
    apply Subtype.ext
    rw [← hr i _ ht,← hr j _ rfl]
    exact hij
  exact congrArg Subtype.val ((e (g j)).injective heq)

theorem Generated.injection (hg : Generated n g z m) (hz : ∀ i, z i < n) :
    ∃ b, n ≤ runs b n + m ∧ ∃ r : π → Units π, Function.Injective r ∧
        (∀ i, g (r i).1 = g i) ∧ ∀ i, b (z (r i)) = true := by
  obtain ⟨w,hw⟩ := hg
  obtain ⟨b,hb,hs⟩ := balance n w
  refine ⟨b,hb,reserve (fun t => half hz t ?_)⟩
  obtain ⟨a,ha⟩ := hw t
  have hp (j) (hj : j < n) : 0 ≤ value w a j := by
    rw [ha j hj]
    exact sum_nonneg (fun _ _ => by split <;> simp)
  apply (hs a hp).trans
  exact le_of_eq (sum_congr rfl fun j hj => by rw [ha j (mem_range.mp hj)])

end DSA.Join.Rows
