/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.DrawPanels
public import DSA.BandMove

@[expose] public section

/-!
# Band estimates from the simultaneous fixing
-/

namespace DSA.Parameters.Trial.Witness
open Address Time Finset Reserve Fixing
open scoped Classical

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {y : ι → ℚ} (h : T.Witness y) {t : ℚ} {z : Coins ι D}

noncomputable def bandPanels : LocalPanels ι D :=
  fun z s d p => (T.bandReps d p.1 p.2).image fun t => h.bandScore z t d s

theorem band_local : T.LocalTests h.bandPanels 250 where
  prior s z z' he := by
    funext d p
    exact image_congr (fun t _ => h.score_prior he t d)
  size _ _ _ _ hp := card_image_le.trans ((bandReps_count hp.1 hp.2).trans
    (Nat.pow_le_pow_right (base_pos T.large) (by decide)))
  valid z s d p _ _ hf := by
    obtain ⟨t,_,rfl⟩ := mem_image.mp hf
    exact h.bandScore_valid z t d s

theorem band_tests (hh : T.PassedTests y h.bandPanels z) (t : ℚ) : h.BandTests z t := by
  intro d hd s _
  by_cases hn : (h.groupAt t d s).Nonempty
  · obtain ⟨q,hq⟩ := hn
    obtain ⟨hm,_,he,hs⟩ := h.group_mem.mp hq
    unfold sourceAt at hs
    rw [he] at hs
    have hc := (active_copy hm hm he.ge).1
    have hp := here_valid hc
    have ht : t ∈ T.onUnit d (T.copyAt d t) (T.position d t) := onUnit_mem.mpr ⟨T.in_copy _ _,rfl⟩
    obtain ⟨v,hv,heq⟩ := bandRep ht
    have hsd := T.lastDraw_le y t (h.homeId q.label) d
    rw [hs] at hsd
    apply h.bandScore_at z hp.1 ht (bandReps_mem hv) heq hsd
    have hl := hh d hd t hc _ s hs (h.bandScore z v d s) (mem_image_of_mem _ hv)
    have hcoin (r : RowId D) : T.coinAt z v r s = T.coinAt z t r s :=
      sameUnit_coin z r hp.1 (bandReps_mem hv) ht hsd
    simp_rw [hcoin]
    exact hl
  · simp [bandScore,not_nonempty_iff_eq_empty.mp hn,mean,allowance]
    positivity

end DSA.Parameters.Trial.Witness
