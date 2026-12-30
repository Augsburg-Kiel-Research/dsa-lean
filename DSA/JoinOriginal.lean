/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinTrailTape
public import DSA.BatchTapeFast

@[expose] public section

/-!
# The instance certificate on the original input

The two exact values refer to the normalized queues produced at
accuracy ε/4. The packing returned on the original input includes
the cost of restoring all the discarded and enlarged requests.
The stream of witness records uses the same normalized queues and
the same number M as the two sweeps.
-/

namespace DSA.Join.BatchPair
open Batch Queue.Global
open Reduction (request)
open Finset

variable {n m M : ℕ} {ε : ℚ} {p : Params}

/-- Convert the normalized certificate to a factor for the original instance. -/
theorem certificate_factor {U D : ℝ} (hd : 0 < D) (ha : p.a = ε/128)
    (hu : U ≤ (1+(p.a:ℝ))*D) :
    (1+(ε:ℝ)/4)*(1+10*(p.a:ℝ))*U/D ≤ 1+ε := by
  have hp := Rat.cast_pos (K := ℝ) |>.mpr p.pos
  have hl : (p.a:ℝ) ≤ 1/100 := by simpa using (Rat.cast_le (K := ℝ)).mpr p.lim
  have he : (ε:ℝ) = 128*(p.a:ℝ) := by rw [ha,Rat.cast_div,Rat.cast_ofNat];ring
  rw [he,show 128*(p.a:ℝ)/4 = 32*p.a by ring,div_le_iff₀ hd]
  apply (mul_le_mul_of_nonneg_left hu (by positivity)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (certificate_ratio hp.le hl) hd.le

/-- All labels in the queue reduction respect both endpoint orders.
The full compatibility condition is used by the lower sweep as well. -/
theorem certificate_trial (X : Instance (Fin n)) (Z : Instance (Fin m))
    [Nonempty (Fin m)] (r : Fin m → Label)
    (he : 0 < ε) (h1 : ε ≤ 1) (hm : 0 < M)
    (hc : construct (request X (ε/4)) = Machine.rows Z)
    (hi : identify (request X (ε/4)) = List.ofFn r) (ht : Queue.Compatible Z r) :
    let p := parameters he h1 hm r
    ∃ t : Fin m → Fin p.Q, Queue.Compatible (normalize Z) t ∧
      Fast.trial (Fast.parameter (Fast.input X ε M),Fast.input X ε M) =
        Code.source (normalize Z) p t := by
  let p := parameters he h1 hm r
  obtain ⟨t,heq,hu⟩ := Tape.label_number (show (univ.image r).card ≤ p.Q from le_rfl)
  refine ⟨t,?_,?_⟩
  · intro i j hj
    obtain ⟨hw,hf⟩ := ht i j (hu _ _ hj)
    exact ⟨congrArg (Z.peak⁻¹ * ·) hw,hf⟩
  · simp only [Fast.trial,Fast.source_input,hc,hi,heq,Fast.count,Reduction.normalizeRows_eq]
    simp only [Fast.input,Fast.parse.decode_enc]
    rfl

/-- Exact rational values from both sweeps and the corresponding packing
on the original input. Failure of the numerical test forces a nonempty
stream, each of whose records identifies a single costly join. -/
def OriginalCertificate (X : Instance (Fin n)) (ε : ℚ) (Y : Instance (Fin m))
    (p : Params) (t : Fin m → Fin p.Q) (ht : Queue.Compatible Y t) : Prop :=
  let hr := compatible_of_all (p := p) ht
  let R := Code.queues hr
  ∃ (U D : ℚ) (z : Fin n → ℚ) (B : ℝ) (ys : List ℚ) (vs : List SplitCode.Event),
    Fast.machine (Fast.input X ε p.M) = Code.resultCode (U,List.ofFn z) ∧
    SplitCode.machine (SplitCode.input Y p t []) = Code.resultCode (D,ys) ∧
    (U:ℝ) = opt (upper R) ∧ (D:ℝ) = opt (lower R) ∧ 0 < D ∧
    (let factor := (1+(ε:ℝ)/4)*(1+10*(p.a:ℝ))*U/D
     X.Approx factor (fun i => (z i : ℝ)) B ∧
       (U ≤ (1+p.a)*D → factor ≤ 1+ε ∧ X.Approx (1+ε) (fun i => (z i : ℝ)) B)) ∧
    SplitCode.stream (Code.input Y p t) = Turing.MultiTapeTM.encList SplitCode.eventCode vs ∧
    ((1+p.a)*D < U → vs ≠ []) ∧ ∀ v ∈ vs, SplitCode.Witness hr v

/-- The same reduced instance gives the certificate for every M ≥ 4/a.
The number of queues is the number of labels actually used. -/
theorem paircert (X : Instance (Fin n)) [Nonempty (Fin n)]
    (he : 0 < ε) (h1 : ε ≤ 1) :
    ∃ (m : ℕ) (Z : Instance (Fin m)) (r : Fin m → Label) (_ : Nonempty (Fin m)),
      m ≤ n^2 ∧ construct (request X (ε/4)) = Machine.rows Z ∧
      identify (request X (ε/4)) = List.ofFn r ∧
      Limits (Rounding.accuracy (ε/4)) Z r ∧
      ∀ {M : ℕ} (hm : 0 < M),
        let p := parameters he h1 hm r
        4/p.a ≤ (M:ℚ) →
        ∃ (t : Fin m → Fin p.Q) (ht : Queue.Compatible (normalize Z) t),
          Fast.trial (Fast.parameter (Fast.input X ε M),Fast.input X ε M) =
            Code.source (normalize Z) p t ∧
          OriginalCertificate X ε (normalize Z) p t ht := by
  obtain ⟨m,Z,r,hmn,hn,hc,hi,hl,hrec⟩ :=
    Queue.Global.spec X (show 0 < ε/4 by positivity) (by linarith)
  let : Nonempty (Fin m) := ⟨⟨0,hmn⟩⟩
  refine ⟨m,Z,r,inferInstance,hn,hc,hi,hl,?_⟩
  intro M hm p hM
  obtain ⟨t,ht,hs⟩ := certificate_trial X Z r he h1 hm hc hi hl.2.2.2.2.1
  refine ⟨t,ht,hs,?_⟩
  let hr := compatible_of_all (p := p) ht
  let R := Code.queues hr
  let U := (Code.program (Code.source (normalize Z) p t) (Batch.budget p.D)).1
  obtain ⟨y,hy,hf,hu⟩ := upper_program hr (Batch.normalized Z)
  obtain ⟨D,x,hx,_,hd⟩ := SplitCode.lower_tape ht (Batch.normalized Z)
  obtain ⟨vs,hvs,hempty,hw⟩ := SplitCode.witness_tape ht (Batch.normalized Z)
  have hp := Fast.param_input X Z (p := p) rfl hs
  have hd' : 1 ≤ (D:ℝ) := hd.symm ▸ opt_low R (Batch.normalized Z)
  have hd₀ := zero_lt_one.trans_le hd'
  have hu' : (D:ℝ) ≤ U := by
    rw [hd,show (U:ℝ) = opt (upper R) from hu]
    exact (Copies.grouping _ _ _).monotone
  let α := (1+10*(p.a:ℝ))*U/D
  have hα : 1 ≤ α := by
    apply (le_div_iff₀ hd₀).mpr
    rw [one_mul]
    exact hu'.trans (le_mul_of_one_le_left (hd₀.le.trans hu')
      (by linarith [Rat.cast_pos (K := ℝ) |>.mpr p.pos]))
  have hcost : (U:ℝ) ≤ α * opt (normalize Z) := by
    unfold α
    rw [show (U:ℝ) = opt (upper R) from hu,hd]
    exact certificate_bound R ht (Batch.normalized Z) hM
  have hg : (normalize Z).Approx α (fun i => (y i:ℝ)) U :=
    ⟨hf,fun _ hT => hcost.trans (mul_le_mul_of_nonneg_left (opt_le hT) (zero_le_one.trans hα))⟩
  obtain ⟨z,B,hz,hb⟩ := hrec α hα _ _ (recover_normalized Z hg)
  have ha : α * (1+(↑(ε/4:ℚ):ℝ)) = (1+(ε:ℝ)/4)*(1+10*(p.a:ℝ))*U/D := by
    unfold α
    rw [Rat.cast_div,Rat.cast_ofNat]
    ring
  rw [ha] at hb
  refine ⟨U,D,z,B,_,vs,?_,hx,hu,hd,Rat.cast_pos.mp hd₀,⟨hb,?_⟩,hvs,?_,hw⟩
  · rw [show p.M = M from rfl,Fast.machine_input X Z hc hp hs hy,hz]
  · intro h
    have hh := certificate_factor (p := p) (ε := ε) (U := U) hd₀ rfl (by exact_mod_cast h)
    exact ⟨hh,hb.1,fun T hT => (hb.2 T hT).trans
      (mul_le_mul_of_nonneg_right hh hT.choose_spec.nonneg)⟩
  · intro h he'
    apply not_lt_of_ge (hempty he')
    rw [← hu,← hd]
    exact_mod_cast h

end DSA.Join.BatchPair
