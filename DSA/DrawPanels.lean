/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.DrawWalk

@[expose] public section

/-!
# Fixing all tests which use an earlier draw

A test at depth d uses rows with last draw s. We collect the local tests
at all places reached in d−s steps, then fix them at the source. Slots
can be recovered from their paths after the fixing.
-/

namespace DSA.Parameters.Trial
open Address Time Finset Reserve Fixing
open scoped Classical

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {y : ι → ℚ} {t : ℚ} {r : RowId D} {s d : ℕ}
    {z : Coins ι D} {p : Place ι} {f : Score D}

abbrev LocalPanels (ι : Type) (D : ℕ) :=
  Coins ι D → ℕ → ℕ → Place ι → Finset (Score D)

structure LocalTests (T : Trial X D H) (L : LocalPanels ι D) (b : ℕ) : Prop where
  prior : ∀ s z z', Before s z z' → L z s = L z' s
  size : ∀ z s d p, T.ValidPlace d p → (L z s d p).card ≤ (base D)^b
  valid : ∀ z s d p, T.ValidPlace d p → ∀ f ∈ L z s d p, ValidScore f

def Holds (T : Trial X D H) (z : Coins ι D) (s : ℕ) (t : ℚ) (f : Score D) : Prop :=
  (∑ r, f r (T.coinAt z t r s)) ≤ (∑ r, mean (f r)) + 1 / (base D : ℚ)^120

def PassedTests (T : Trial X D H) (y : ι → ℚ) (L : LocalPanels ι D) (z : Coins ι D) : Prop :=
  ∀ d < stages D, ∀ t, T.hasCopy d t → ∀ r, ∀ s, T.lastDraw y t r d = s →
    ∀ f ∈ L z s d (T.here t d), T.Holds z s t f

def both (L M : LocalPanels ι D) : LocalPanels ι D :=
  fun z s d p => L z s d p ∪ M z s d p

variable {L M : LocalPanels ι D}

theorem LocalTests.combine (hL : T.LocalTests L 250) (hM : T.LocalTests M 250) :
    T.LocalTests (both L M) 251 where
  prior s z z' he := by funext d p; unfold both; rw [hL.prior s z z' he,hM.prior s z z' he]
  size z s d p hp := by
    refine card_union_le _ _ |>.trans ((add_le_add (hL.size z s d p hp) (hM.size z s d p hp)).trans ?_)
    rw [← mul_two,show (251:ℕ) = 250+1 from rfl,pow_succ]
    exact Nat.mul_le_mul_left _ (by have := base_large T.large; omega)
  valid z s d p hp f hf := (mem_union.mp hf).elim (hL.valid z s d p hp f) (hM.valid z s d p hp f)

noncomputable def collectTests (T : Trial X D H) (y : ι → ℚ) (L : LocalPanels ι D) : Panels ι D :=
  fun z s V u => (range (stages D)).biUnion fun k =>
    (T.walk y s (V,u) k).biUnion (L z s (s+k))

theorem stages_le_base (D : ℕ) : stages D ≤ base D :=
  (Nat.le_self_pow (by decide : 6 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 10^6))

theorem LocalTests.admissible (h : T.LocalTests L 251) (y : ι → ℚ) :
    T.AdmissibleTests (T.collectTests y L) where
  prior s z z' he := by funext V u; unfold collectTests; rw [h.prior s z z' he]
  bounds z s _ V hv := by
    have hh := base_large T.large
    constructor
    · intro u hu
      have hp : T.ValidPlace s (V,u) := ⟨hv,hu⟩
      have hc : (range (stages D)).card ≤ (base D)^1 := by
        rw [card_range,pow_one]
        exact stages_le_base D
      have he (k : ℕ) (hk : k ∈ range (stages D)) :
          ((T.walk y s (V,u) k).biUnion (L z s (s+k))).card ≤ (base D)^(134*base D+251) := by
        refine count_union ((walk_count y hp k).trans ?_)
          (fun a ha => h.size _ _ _ a (walk_valid hp ha))
        exact Nat.pow_le_pow_right (by omega)
          (Nat.mul_le_mul_left 134 ((mem_range.mp hk).le.trans (stages_le_base D)))
      refine (count_union hc he).trans ?_
      unfold testBound
      exact Nat.pow_le_pow_right (by omega) (by omega)
    · intro u hu f hf
      obtain ⟨k,_,hf⟩ := mem_biUnion.mp hf
      obtain ⟨a,ha,hf⟩ := mem_biUnion.mp hf
      exact h.valid _ _ _ _ (walk_valid ⟨hv,hu⟩ ha) f hf

theorem LocalTests.passed (h : T.LocalTests L 251) (y : ι → ℚ) :
    ∃ z, T.PassedTests y L z := by
  obtain ⟨z,hz⟩ := fix_tree (h.admissible y)
  refine ⟨z,?_⟩
  intro d hd t ht r s hs f hf
  have hsd := T.lastDraw_le y t r d
  rw [hs] at hsd
  obtain ⟨V,hv,htv⟩ := ht
  have hp := earlier_copy hv htv hsd
  have hq : f ∈ T.collectTests y L z s (T.copyAt s t) (T.position s t) := by
    refine mem_biUnion.mpr ⟨d-s,mem_range.mpr (by omega),mem_biUnion.mpr
      ⟨T.here t d,walk_mem ⟨V,hv,htv⟩ hs,?_⟩⟩
    rwa [Nat.add_sub_of_le hsd]
  have hh := hz s (hsd.trans_lt hd) _ hp _ (mem_image_of_mem _ (T.in_copy _ t)) f hq
  simp_rw [unitPeriod_eq hp (T.in_copy _ t)] at hh
  exact hh

theorem paired_tests (hL : T.LocalTests L 250) (hM : T.LocalTests M 250) (y : ι → ℚ) :
    ∃ z, T.PassedTests y L z ∧ T.PassedTests y M z := by
  obtain ⟨z,hz⟩ := (hL.combine hM).passed y
  exact ⟨z,fun d hd t ht r s hs f hf => hz d hd t ht r s hs f (mem_union_left _ hf),
    fun d hd t ht r s hs f hf => hz d hd t ht r s hs f (mem_union_right _ hf)⟩

end DSA.Parameters.Trial
