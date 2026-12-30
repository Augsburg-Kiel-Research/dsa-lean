/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeChoice

@[expose] public section

/-!
# Numbering the runs on the specified slots

A rank is constant between two specified slots of the same colour when
all intervening specified slots have that colour. Unspecified slots
inherit the preceding rank, with the initial value zero.
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

def paint (k : ℕ) := decide (k % 2 = 1)

theorem paint_succ (k : ℕ) : paint (k+1) = !paint k := by
  apply Bool.eq_iff_iff.mpr
  simp only [paint,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
  omega

structure Runs (T : Finset ℚ) (color : ℚ → Bool) where
  rank : ℚ → ℕ
  top : ℕ
  mono : Monotone rank
  bound : ∀ t, rank t ≤ top
  hit : ∀ k, 0 < k → k ≤ top → ∃ t ∈ T, rank t = k
  correct : ∀ t ∈ T, paint (rank t) = color t
  flat : ∀ x ∈ T, ∀ y ∈ T, x ≤ y →
    (∀ z ∈ T, x ≤ z → z ≤ y → color z = color x) → rank x = rank y

theorem runs (T : Finset ℚ) (color : ℚ → Bool) : Nonempty (Runs T color) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hn : T.Nonempty
    · let y := T.max' hn
      have hy : y ∈ T := max'_mem _ _
      obtain ⟨r⟩ := ih _ (erase_ssubset hy)
      let n := if paint r.top = color y then r.top else r.top + 1
      have hn₁ : r.top ≤ n := by unfold n; split <;> omega
      have hn₂ : paint n = color y := by
        unfold n
        split
        · assumption
        rename_i h
        rw [paint_succ]
        cases h₁ : paint r.top <;> cases h₂ : color y <;> simp_all only [Bool.not_false,
          Bool.not_true,not_true_eq_false]
      let f := fun t => if t < y then r.rank t else n
      have hlt (x : ℚ) (hx : x ∈ T.erase y) : x < y := by
        obtain ⟨hne,hx⟩ := mem_erase.mp hx
        exact lt_of_le_of_ne (le_max' _ _ hx) hne
      refine ⟨⟨f,n,?_,?_,?_,?_,?_⟩⟩
      · intro x z hxz
        unfold f
        split <;> split
        · exact r.mono hxz
        · exact (r.bound _).trans hn₁
        · linarith
        · exact le_rfl
      · intro t
        unfold f
        split
        · exact (r.bound _).trans hn₁
        · exact le_rfl
      · intro k hk hk'
        by_cases ht : k ≤ r.top
        · obtain ⟨t,ht,he⟩ := r.hit k hk ht
          exact ⟨t,mem_of_mem_erase ht,by simp [f,hlt t ht,he]⟩
        have he : n = k := by
          have : n ≤ r.top+1 := by unfold n; split <;> omega
          omega
        exact ⟨y,hy,by simp [f,he]⟩
      · intro t ht
        by_cases he : t = y
        · subst t
          simpa [f] using hn₂
        have hm := mem_erase.mpr ⟨he,ht⟩
        simp [f,hlt _ hm,r.correct _ hm]
      · intro x hx z hz hxz hc
        by_cases he : x = y
        · exact congrArg f (le_antisymm hxz (he ▸ le_max' _ _ hz))
        have hx' := mem_erase.mpr ⟨he,hx⟩
        unfold f
        rw [ite_eq_left (hlt x hx')]
        have hf (u : ℚ) (hu : u ∈ T.erase y) (hxu : x ≤ u) (huz : u ≤ z) :
            r.rank x = r.rank u := r.flat x hx' u hu hxu
          (fun v hv hxv hvu => hc v (mem_of_mem_erase hv) hxv (hvu.trans huz))
        by_cases hz' : z = y
        · subst z
          have ht : r.rank x = r.top := by
            by_cases h0 : 0 < r.top
            · obtain ⟨u,hu,hu'⟩ := r.hit _ h0 le_rfl
              rcases le_total x u with h | h
              · exact (hf u hu h (hlt _ hu).le).trans hu'
              exact le_antisymm (r.bound _) (hu' ▸ r.mono h)
            have := r.bound x
            omega
          have hcol : paint r.top = color y := by
            rw [← ht,r.correct _ hx',hc y hy hxz le_rfl]
          simp [n,hcol,ht]
        · have hz'' := mem_erase.mpr ⟨hz',hz⟩
          rw [ite_eq_left (hlt _ hz'')]
          exact hf z hz'' hxz le_rfl
    · rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨⟨fun _ => 0,0,monotone_const,fun _ => le_rfl,
        fun k hk hk' => by omega,by simp,by simp⟩⟩

end
end DSA.Batch.Change
