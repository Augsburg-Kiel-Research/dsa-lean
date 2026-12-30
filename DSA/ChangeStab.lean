/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeProfile

@[expose] public section

/-!
# Disjoint families and stabbing slots for finite families of half-open intervals

For rational endpoints, choose a latest *start* and recurse to its
left. This avoids any assumption of an immediately preceding slot.
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {X : Instance ι} {y : ι → ℝ} {S A : Finset ι}
    {w v : ι → ι → ℝ} {B H : ℝ} {i j : ι}


namespace Stabbing
variable {α : Type} {I J : Finset α} {l r : α → ℚ} {T : Finset ℚ}

def At (l r : α → ℚ) (i : α) (t : ℚ) := l i ≤ t ∧ t < r i
def Apart (l r : α → ℚ) (I : Finset α) :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ t, At l r i t → ¬At l r j t
def Hits (l r : α → ℚ) (I : Finset α) (T : Finset ℚ) :=
  ∀ i ∈ I, ∃ t ∈ T, At l r i t

theorem dual (h : Hits l r I T) (hs : J ⊆ I) (ha : Apart l r J) :
    J.card ≤ T.card := by
  choose! f hf ht using h
  apply card_le_card_of_injOn f (fun i hi => hf i (hs hi))
  intro i hi j hj he
  by_contra hn
  exact ha i hi j hj hn _ (ht i (hs hi)) (he.symm ▸ ht j (hs hj))

theorem greedy (hv : ∀ i ∈ I, l i < r i) :
    ∃ J ⊆ I, Apart l r J ∧ ∃ T, Hits l r I T ∧ T.card = J.card := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases hn : I.Nonempty
    · obtain ⟨i,hi,hl⟩ := I.exists_max_image l hn
      let K := I.filter fun j => ¬At l r j (l i)
      have hs : K ⊆ I := filter_subset _ _
      have hni : i ∉ K := fun h => (mem_filter.mp h).2 ⟨le_rfl,hv _ hi⟩
      obtain ⟨J,hj,ha,T,ht,he⟩ :=
        ih K ⟨hs,fun h => hni (h hi)⟩ (fun j hj => hv j (hs hj))
      have sep (j : α) (h : j ∈ J) (t : ℚ) (hj' : At l r j t) (hi' : At l r i t) : False :=
        (mem_filter.mp (hj h)).2 ⟨hl _ (hs (hj h)),hi'.1.trans_lt hj'.2⟩
      have ha' : Apart l r (insert i J) := by
        intro a hh₁ b hh₂ hne t hta htb
        rcases mem_insert.mp hh₁ with rfl|h₁ <;> rcases mem_insert.mp hh₂ with rfl|h₂
        · exact hne rfl
        · exact sep _ h₂ _ htb hta
        · exact sep _ h₁ _ hta htb
        · exact ha _ h₁ _ h₂ hne t hta htb
      have ht' : Hits l r I (insert (l i) T) := by
        intro a h
        by_cases hc : At l r a (l i)
        · exact ⟨l i,mem_insert_self _ _,hc⟩
        · obtain ⟨u,hu,hu'⟩ := ht a (mem_filter.mpr ⟨h,hc⟩)
          exact ⟨u,mem_insert_of_mem hu,hu'⟩
      have hsub : insert i J ⊆ I := insert_subset hi (hj.trans hs)
      refine ⟨_,hsub,ha',_,ht',le_antisymm ?_ (dual ht' hsub ha')⟩
      rw [card_insert_of_notMem (show i ∉ J from fun h => hni (hj h)), ← he]
      exact card_insert_le _ _
    · rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨∅,Subset.rfl,by simp [Apart],∅,by simp [Hits],rfl⟩

end Stabbing
end
end DSA.Batch.Change
