/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchRoute
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-!
# Summing independent queue assignments

The batch length and the corresponding weight v can vary among queues.
The upper bound V on those weights is uniform.
-/
namespace DSA.Batch
open Finset
open scoped Classical

variable {ι κ ρ : Type} [Fintype κ] [Fintype ρ] [DecidableEq ρ]

structure Family (X : Instance ι) (S : Finset ι) (a V : ℝ) (κ : Type) where
  n : κ → ℕ
  sub : κ → Finset ι
  subset : ∀ q, sub q ⊆ S
  dis : ∀ q r, q ≠ r → Disjoint (sub q) (sub r)
  hull : ∀ q, Instance (Fin (n q))
  members : ∀ q, Fin (n q) → Finset ι
  weight : κ → ℝ
  lines : ∀ q, Line X (hull q) (members q) (sub q) (weight q)
  upper : ∀ q, weight q ≤ V
  lower : ∀ q, V ≤ (1+a)*weight q
  height : ∀ q b, ((hull q).height b:ℝ) = V

variable {X : Instance ι} {S : Finset ι} {a V : ℝ} {w : ι → Option ρ → ℝ}
    {J : ρ → Window}

namespace Family
variable (F : Family X S a V κ)

abbrev Label := Σ q, Fin (F.n q)

def boxes : Instance F.Label where
  start b := (F.hull b.1).start b.2
  stop b := (F.hull b.1).stop b.2
  height b := (F.hull b.1).height b.2
  valid b := (F.hull b.1).valid b.2
  pos b := (F.hull b.1).pos b.2

omit [Fintype κ] in
theorem uniform (b : F.Label) : (F.boxes.height b:ℝ) = V := F.height _ _

omit [Fintype ρ] in
theorem assigned_card (f : F.Label → Option ρ) (r : Option ρ) (t : ℚ) :
    (assigned F.boxes f r t).card =
      ∑ q, (assigned (F.hull q) (fun i => f ⟨q,i⟩) r t).card := by
  have count {α : Type} (s : Finset α) : s.card = ∑ _ ∈ s, (1:ℕ) := by simp
  simp only [assigned,Instance.live,filter_filter,count]
  rw [sum_filter,Fintype.sum_sigma]
  simp_rw [sum_filter]
  rfl

omit [DecidableEq ρ] in
theorem sub_load (hw : Portions X S J w) (r : Option ρ) (t : ℚ) :
    ∑ q, atTime X (F.sub q) w r t ≤ atTime X S w r t := by
  let g (q : κ) := active X (F.sub q) t
  have hd : Set.PairwiseDisjoint ((univ : Finset κ) : Set κ) g := by
    intro q _ r _ hn
    exact (F.dis q r hn).mono (filter_subset _ _) (filter_subset _ _)
  have he : univ.biUnion g ⊆ active X S t := by
    intro i hi
    obtain ⟨q,_,h⟩ := mem_biUnion.mp hi
    exact mem_filter.mpr ⟨F.subset _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun i => w i r) he
    (fun i hi _ => hw.nonneg _ (mem_filter.mp hi).1 _))
  rw [sum_biUnion hd]
  exact le_rfl

theorem route (ha : 0 ≤ a) (hw : Portions X S J w) :
    ∃ f : F.Label → Option ρ, (∀ b r, f b = some r → Contains (J r) F.boxes b) ∧
      ∀ r t, ((assigned F.boxes f r t).card:ℝ) * V ≤
        (1+a) * (atTime X S w r t + allowance J t r * (Fintype.card κ:ℝ) * V) := by
  have hs (q : κ) : Portions X (F.sub q) J w := ⟨fun i hi => hw.nonneg i (F.subset q hi),
    fun i hi => hw.sum i (F.subset q hi),fun i hi => hw.allowed i (F.subset q hi)⟩
  choose g hg hr using fun q => (F.lines q).route (hs q)
  refine ⟨fun b => g b.1 b.2,fun b r he => hg b.1 b.2 r he,?_⟩
  intro r t
  have hn : 0 ≤ allowance J t r := by cases r <;> unfold allowance <;> positivity
  have hb (q : κ) :
      ((assigned (F.hull q) (g q) r t).card:ℝ)*V ≤
        (1+a)*(atTime X (F.sub q) w r t + allowance J t r * V) := by
    apply (mul_le_mul_of_nonneg_left (F.lower q) (Nat.cast_nonneg _)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((hr q r t).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (F.upper q) hn) _)) (by positivity)
  rw [F.assigned_card,Nat.cast_sum,sum_mul]
  apply (sum_le_sum (s := univ) (fun q _ => hb q)).trans
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,mul_left_comm (Fintype.card κ:ℝ),
    ← mul_assoc (allowance J t r)]
  exact mul_le_mul_of_nonneg_left (add_le_add_left (F.sub_load hw _ _) _) (by positivity)

end Family
end DSA.Batch
