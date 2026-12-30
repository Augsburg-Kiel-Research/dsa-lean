/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeInterfaces

@[expose] public section

/-!
# Summing charges along a strip

A path cannot cross a selected run. The same list of 2p interface
potentials can be used along every arc, and their sum pays for every
class change on that arc.
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {X : Instance ι} {y : ι → ℝ} {S A : Finset ι}
    {w v : ι → ι → ℝ} {B H : ℝ} {i j : ι}

variable {s : ℕ} {T : Table s} {c : Fin s} {label : ι → ℕ}

theorem Labelled.cost (h : Labelled X A T c label)
    (P : Plan T) (hk : ∀ i ∈ A, label i ∉ P.cuts c)
    (hb : 0 ≤ B)
    (hw : ∀ i ∈ A, ∀ j ∈ A, Arc X y i j → 0 ≤ w i j)
    (he : ∀ i ∈ A, ∀ j ∈ A, Arc X y i j → label i = label j → w i j = 0)
    (hp : ∀ x z, x ≤ z → Budget X y (view X A x z) w B) :
    Budget X y A w (↑(2*len s:ℕ)*B) := by
  choose score hs harc using h.interface hb hw hp
  let lo := fun i => P.before c (label i)
  let r := 2 * len s
  let z := fun i => ∑ k ∈ range r, score (lo i+k) i
  refine Potential.budget ⟨z,?_,?_⟩
  · intro i hi
    refine ⟨sum_nonneg fun k _ => (hs _ _ hi).1,?_⟩
    exact (sum_le_card_nsmul _ _ B (fun k _ => (hs _ _ hi).2)).trans_eq
      (by rw [nsmul_eq_mul,card_range])
  intro i hi j hj ha
  have h₁ := h.adjacent hi hj ha.1
  have h₂ := h.adjacent hj hi (X.meet_symm ha.1)
  have cut : lo i = lo j := by
    unfold lo
    rcases lt_trichotomy (label i) (label j) with hh|hh|hh
    · have h' : label j = label i+1 := by omega
      rw [h']
      exact P.next c _ (by rw [← h']; exact hk _ hj)
    · rw [hh]
    · have h' : label i = label j+1 := by omega
      rw [h']
      exact (P.next c _ (by rw [← h']; exact hk _ hi)).symm
  unfold z
  rw [← cut]
  by_cases hh : label i = label j
  · rw [he _ hi _ hj ha hh,add_zero]
    exact sum_le_sum fun _ _ => (harc _ _ hi _ hj ha).1
  let m := min (label i) (label j)
  have hlo : lo i ≤ m := le_min (P.before_le _ _) (cut ▸ P.before_le _ _)
  have hnear : label i < lo i + r := P.near c _ (h.upper hi)
  have hm : m - lo i ∈ range r := mem_range.mpr (by unfold m; omega)
  have hp' : score (lo i+(m-lo i)) i + w i j ≤ score (lo i+(m-lo i)) j := by
    rw [Nat.add_sub_of_le hlo]
    exact (harc m _ hi _ hj ha).2 (by unfold m; omega)
  rw [← sum_erase_add _ _ hm,← sum_erase_add _ (fun k => score (lo i+k) j) hm,add_assoc]
  exact add_le_add (sum_le_sum fun _ _ => (harc _ _ hi _ hj ha).1) hp'

end
end DSA.Batch.Change
