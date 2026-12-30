/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinTrailRecords

@[expose] public section

namespace DSA.Join.BatchPair.SplitCode
open Batch Machine Copies

/-! The exhaustive variant of the witness search. The tape returns
the flagged steps. An empty list certifies the approximation test.
Every record contains enough data to reconstruct the normalized
operation and both exact costs. -/

variable {n : ℕ} {Y : Instance (Fin n)} {p : Params} {r : Fin n → Fin p.Q}
    (hr : Compatible Y p r) {e g : Fin p.Q → ℕ} {ts : List Job} {a : Job}


def Witness (v : Event) :=
  let R := Code.queues hr
  ∃ e g i, e ≤ initial R ∧ ∃ hs : Next (upper R) (tag R) e g i,
    let hp := each_pos (upper R) (tag R) e i
    let A := normalized (upper R) (tag R) e hp
    let B := normalized (upper R) (tag R) g hp
    v.1 = job (upper R) (tag R) i (e (tag R i)) ∧ v.2.1 = options hr e ∧
    v.2.2.1 = options hr g ∧ (v.2.2.2.1:ℝ)/v.1.2.1 = opt A ∧
    (v.2.2.2.2:ℝ)/v.1.2.1 = opt B ∧
    Operation A B (hs.1.parent (tag R)) (label (tag R) g) (tag R i) (128*p.Q/p.a^3) ∧
    p.a*p.M/2 ≤ A.peak ∧ A.peak ≤ 4/half p ∧
      (p.a:ℝ)/(p.Q*depth p) < (opt B-opt A)/A.peak

theorem witness (hc : Queue.Compatible Y r) (hy : Y.peak = 1) {v : Event}
    (hv : ExactStep hr v)
    (ht : thresholdGain (Code.source Y p r) (pad p) < gain v) : Witness hr v := by
  let R := Code.queues hr
  have hh := plan R hc hy
  obtain ⟨e,g,i,he,hs,ha,h₁,h₂,h₃,h₄⟩ := hv
  obtain ⟨hl,hu⟩ := hh.peak_range he hs
  have ho := hh.operation he hs
  rw [min_peak] at hl
  rw [ratio] at ho
  refine ⟨e,g,i,he,hs,ha,h₁,h₂,?_,?_,ho,hl,hu,?_⟩
  · rw [ha,h₃,normalized_opt];rfl
  · rw [ha,h₄,normalized_opt];rfl
  have hk := Rat.cast_lt (K := ℝ) |>.mpr ht
  rw [threshold_eq hr hc hy,gain,Rat.cast_sub,h₃,h₄] at hk
  have hd : (upper R).peak ≤ (lower R).peak := (peak_eq R).le
  have hz : ((upper R).peak:ℝ) ≤ opt (lower R) :=
    (Rat.cast_le.mpr hd).trans (peak_le_opt _)
  have hp := Rat.cast_pos (K := ℝ) |>.mpr p.pos
  have hn := p.queues
  have hd' := depth_pos p
  have hq : (p.a:ℝ)/(p.Q*depth p)*(upper R).peak ≤
      (p.a:ℝ)*opt (lower R)/(p.Q*depth p) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz hp.le) (by positivity)
  have hm := hq.trans_lt hk
  have hx := each_pos (upper R) (tag R) e i
  have hx' := Rat.cast_pos (K := ℝ) |>.mpr hx
  have hp' : 0 < (upper R).peak := zero_lt_one.trans_le hh.low
  rw [normalized_opt,normalized_opt,normalized_peak,Rat.cast_div,← sub_div]
  exact (lt_div_iff₀ (div_pos (Rat.cast_pos.mpr hp') hx')).mpr
    (by rw [← mul_div_assoc]; exact (div_lt_div_iff_of_pos_right hx').mpr hm)

theorem audit_spec (hc : Queue.Compatible Y r) (hy : Y.peak = 1) :
    let R := Code.queues hr
    let vs := audit (Code.source Y p r) (pad p)
    (vs = [] → opt (upper R) ≤ (1+(p.a:ℝ))*opt (lower R)) ∧
      ∀ v ∈ vs, Witness hr v := by
  let R := Code.queues hr
  have hs := tasks_trail hr hc
  obtain ⟨hu,hv⟩ := inspect hr hy (thresholdGain (Code.source Y p r) (pad p)) le_rfl hs
  refine ⟨fun h => ?_,fun v hx => witness hr hc hy (hv _ hx).1 (hv _ hx).2⟩
  specialize hu h
  rw [threshold_eq hr hc hy,hs.length] at hu
  have hq := p.queues
  have hd := depth_pos p
  have hs' := Rat.cast_pos (K := ℝ) |>.mpr p.pos
  have hn : 0 ≤ opt (lower R) := zero_le_one.trans (opt_low R hy)
  have hh : ((∑ r,initial R r : ℕ):ℝ) ≤ (p.Q:ℝ)*depth p := by exact_mod_cast steps R
  apply hu.trans
  apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_right hh (by
    change 0 ≤ (p.a:ℝ)*opt (lower R)/(p.Q*depth p)
    positivity)) _)
  change opt (lower R) + (p.Q:ℝ)*depth p*((p.a:ℝ)*opt (lower R)/(p.Q*depth p)) ≤ (1+(p.a:ℝ))*opt (lower R)
  rw [mul_div_cancel₀ _ (by positivity : (p.Q:ℝ)*depth p ≠ 0)]
  exact le_of_eq (by ring)

theorem stream_bound (Y : Instance (Fin n)) (p : Params) (r : Fin n → Fin p.Q) :
    parameter (Code.input Y p r) = peakBound p.Q p.M ⌈1/p.a⌉₊ := by
  rw [parameter,Code.input,Code.sourceDecoder.decode_enc]
  rfl

theorem witness_tape (hc : Queue.Compatible Y r) (hy : Y.peak = 1) :
    let h := compatible_of_all (p := p) hc
    let R := Code.queues h
    ∃ vs, stream (Code.input Y p r) = (Turing.MultiTapeTM.encList eventCode) vs ∧
      (vs = [] → opt (upper R) ≤ (1+(p.a:ℝ))*opt (lower R)) ∧ ∀ v ∈ vs, Witness h v := by
  refine ⟨_,?_,audit_spec _ hc hy⟩
  simp only [stream,packet,parameter,Code.input,Code.sourceDecoder.decode_enc]
  rfl

end DSA.Join.BatchPair.SplitCode
