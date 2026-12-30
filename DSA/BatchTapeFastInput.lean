/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchTapeFastProgram

@[expose] public section

namespace DSA.Batch.Fast
open Machine Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

open Finset Queue.Global
open Reduction (request)
open Join.BatchPair.Tape (label_number)

variable {n m M : ℕ} {ε : ℚ} (X : Instance (Fin n)) (Z : Instance (Fin m))
  [Nonempty (Fin m)] (tag : Fin m → Label)
  (he : 0 < ε) (h1 : ε ≤ 1) (hm : 0 < M)

theorem accuracy_le {p : Params} (ha : p.a = ε/128) :
    Rounding.accuracy (ε/4) ≤ p.D := by
  have hp := p.pos
  have ht := p.lim
  have h : p.a^2 ≤ ε/4 := by nlinarith
  apply Nat.ceil_mono
  apply (one_div_le_one_div_of_le (pow_pos hp _) h).trans
  exact div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le p.Q1 p.M1) (sq_nonneg _)

omit [Nonempty (Fin m)] in
theorem count :
    (List.ofFn tag).dedup.length = (univ.image tag).card := by
  have h : (List.ofFn tag).dedup.toFinset = univ.image tag := by ext; simp [List.mem_ofFn]
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup _),h]

theorem trial_input
    (hc : construct (request X (ε/4)) = Machine.rows Z)
    (hi : identify (request X (ε/4)) = List.ofFn tag)
    (ht : Queue.Compatible Z tag) :
    let p := parameters he h1 hm tag
    ∃ t : Fin m → Fin p.Q, Compatible (normalize Z) p t ∧
      trial (parameter (input X ε M),input X ε M) = Code.source (normalize Z) p t := by
  let p := parameters he h1 hm tag
  obtain ⟨t,heq,hu⟩ := label_number (show (univ.image tag).card ≤ p.Q from le_rfl)
  refine ⟨t,compatible_of_all ?_,?_⟩
  · intro i j hj
    obtain ⟨hw,hf⟩ := ht i j (hu _ _ hj)
    exact ⟨congrArg (Z.peak⁻¹ * ·) hw,hf⟩
  · simp only [trial,source_input,hc,hi,heq,count,Reduction.normalizeRows_eq]
    simp only [input,parse.decode_enc]
    rfl

theorem param_input {p : Params} {t : Fin m → Fin p.Q}
    (ha : p.a = ε/128)
    (hs : trial (parameter (input X ε M),input X ε M) = Code.source (normalize Z) p t) :
    param (input X ε M) = p.D := by
  rw [param,degree,hs]
  change max (parameter (input X ε M)) p.D = p.D
  simp only [parameter,input,parse.decode_enc]
  exact max_eq_right (accuracy_le ha)

theorem machine_input {p : Params} {t : Fin m → Fin p.Q}
    (hc : construct (request X (ε/4)) = Machine.rows Z)
    (hp : param (input X ε M) = p.D)
    (hs : trial (parameter (input X ε M),input X ε M) = Code.source (normalize Z) p t)
    {y : Fin m → ℚ}
    (hy : (Code.program (Code.source (normalize Z) p t) (Batch.budget p.D)).2 = List.ofFn y) :
    machine (input X ε M) = Code.resultCode
      ((Code.program (Code.source (normalize Z) p t) (Batch.budget p.D)).1,
       restore (request X (ε/4),List.ofFn fun i => Z.peak*y i)) := by
  simp only [machine,hp,dispatch,source_input,hc,hs,hy,Reduction.scaleAddresses,Machine.peak_eq,
    List.map_ofFn,Function.comp_def]

theorem comparison {p : Params} {A : ℚ} {y : Fin m → ℚ}
    (hy : (normalize Z).Fits (fun i => (y i:ℝ)) A)
    (ha : (A:ℝ) ≤ (1+5*(p.a:ℝ))*benchmark p (normalize Z)) :
    ∃ α, 1 ≤ α ∧ (normalize Z).Approx α (fun i => (y i:ℝ)) A ∧
      (Good p (normalize Z) → α = (1+5*(p.a:ℝ))^2) := by
  by_cases hg : Good p (normalize Z)
  · exact ⟨_,one_le_pow₀ (by linarith [Contact.error p]),of_good hg hy ha,fun _ => rfl⟩
  · refine ⟨A,by simpa [normalized] using hy.peak_le,⟨hy,?_⟩,fun h => (hg h).elim⟩
    rintro H ⟨x,hx⟩
    exact le_mul_of_one_le_right hy.nonneg (by simpa [normalized] using hx.peak_le)

end DSA.Batch.Fast
