/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.MaskMove
public import DSA.DrawPanels

@[expose] public section

/-!
# Reserve estimates from the simultaneous fixing

At each place reached by a draw, test its old index against the masks
in each child. The last step into that child need not continue the draw.
-/

namespace DSA.Parameters.Trial
open Address Time Finset Reserve Fixing
open scoped Classical

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {y : ι → ℚ} {t v : ℚ} {s d : ℕ} {V : Node ι}
    {z : Coins ι D}

noncomputable def maskPanels (T : Trial X D H) (y : ι → ℚ) : LocalPanels ι D :=
  fun z s d p => (T.offspring d p.1 p.2).biUnion fun V =>
    (T.maskReps y (d+1) V).biUnion fun v => univ.image (T.reserveScore y z v d s)

theorem requestTest_count (hd : 1024 ≤ D) :
    (univ : Finset (RequestTest D)).card ≤ (base D)^3 := by
  have hb := base_large hd
  simp only [card_univ,RequestTest,Fintype.card_prod,Fintype.card_option,Fintype.card_fin]
  rw [
    pow_succ,sq,← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)

theorem mask_local (T : Trial X D H) (y : ι → ℚ) : T.LocalTests (T.maskPanels y) 250 where
  prior s z z' he := by
    funext d p
    have hh (t : ℚ) : T.reserveScore y z t d s = T.reserveScore y z' t d s :=
      funext fun j => T.score_prior y he t d j
    simp only [maskPanels,hh]
  size z s d p hp := by
    have hm (V : Node ι) (hv : V ∈ T.offspring d p.1 p.2) :
        ((T.maskReps y (d+1) V).biUnion fun v =>
          univ.image (T.reserveScore y z v d s)).card ≤ (base D)^203 :=
      count_union (maskReps_spec y (mem_filter.mp hv).1).2
        (fun _ _ => card_image_le.trans (requestTest_count T.large))
    exact (count_union (offspring_small hp.1 hp.2) hm).trans
      (Nat.pow_le_pow_right (base_pos T.large) (by decide))
  valid z s d p _ _ hf := by
    obtain ⟨_,_,hf⟩ := mem_biUnion.mp hf
    obtain ⟨v,_,hf⟩ := mem_biUnion.mp hf
    obtain ⟨j,_,rfl⟩ := mem_image.mp hf
    exact T.score_valid y z v d s j

theorem mask_tests (hh : T.PassedTests y (T.maskPanels y) z) (t : ℚ) : T.ReserveTests y z t := by
  intro d hd ht s _ j
  by_cases hn : ∃ r, T.lastDraw y t r d = s
  · obtain ⟨r,hr⟩ := hn
    have hc := (here_valid ht).1
    have hv : T.copyAt (d+1) t ∈ T.copies (d+1) := hc
    obtain ⟨v,hv',he⟩ := maskRep y hv (T.in_copy _ t)
    have ht' := (maskReps_spec y hv).1 hv'
    have hm : T.reserveScore y z v d s j ∈ T.maskPanels y z s d (T.here t d) :=
      mem_biUnion.mpr ⟨_,enter_child ht,mem_biUnion.mpr ⟨_,hv',mem_image_of_mem _ (mem_univ j)⟩⟩
    have hc' : T.hasCopy d t := ⟨_,earlier_copy hv (T.in_copy _ t) (Nat.le_succ d),T.in_copy _ _⟩
    have h₁ := hh d (by omega) t hc' r s hr _ hm
    have h₂ := reserve_move z hv (T.in_copy _ t) ht' he s j (fun r => T.coinAt z t r s)
    have h₃ := mean_move (reserve_move z hv ht' (T.in_copy _ t) he.flip s j)
    unfold Holds at h₁
    simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
    linarith
  · push Not at hn
    simp [reserveScore,hn,mean]
    positivity

end DSA.Parameters.Trial
