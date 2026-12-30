/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMPipelineDispatch
@[expose] public section

namespace DSA.RAM.Peak.Pipeline.Bank
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

/-! Uniform bit-time bound. Neither the circuit nor the constants depend
on the instance or the accuracy. All children are executed serially.
The output has one signed dyadic exponent and one integer per request. -/

set_option exponentiation.threshold 512

variable {n T : ℕ} {ε : ℚ} {p : Cmd}

def duration (p : Cmd) (L d : ℕ) := 66048 * time (rate p) L d

theorem unit_le (T : ℕ) : unitTime T ≤ 129*billed T := by
  have hh := fee_le T
  have hp : 0 < billed T := Nat.mul_pos
    (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.pow_pos (Nat.succ_pos _))
  unfold unitTime
  omega

theorem budget (p : Cmd) (L d : ℕ) (hd : 0 < d) :
    512*unitTime (rate p * cap L d) ≤ duration p L d := by
  have he := billed_le (C:=rate p) (L:=L) hd le_rfl
  have ht := (unit_le _).trans (Nat.mul_le_mul_left 129 he)
  rw [duration];omega

theorem machine (hp : Kernel p) (X : Instance (Fin n)) (he : 0 < ε) (h1 : ε ≤ 1) :
    let I := endpoints X
    let J := Height.input X ε
    let L := inputLength I + inputLength J
    let d := ⌈1/ε⌉₊
    let T := duration p L d
    let r := (Network.algorithm p).run I J T
    r.ok = true ∧ r.time ≤ T ∧ Answer X ε r.out := by
  let L := Order.totalLength X ε
  let d := Height.d ε
  let V := rate p * cap L d
  have ht := budget p L d (Height.dp he)
  have hk : fee V ≤ duration p L d := by
    apply le_trans _ ht
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 512))
  have hs : ∃ ys t w, Run p (endpoints X) (Height.input X ε) ys t w ∧ Answer X ε ys ∧
      base (endpoints X) (Height.input X ε) t ≤ V := by
    cases n with
    | zero => exact no_jobs p X he
    | succ _ => exact nonempty hp X he h1
  obtain ⟨ys,t,w,h,ha,hv⟩ := hs
  have hr := run_code h hv hk
  exact ⟨hr.ok,hr.time.trans ((Nat.mul_le_mul_right _ (Network.node_count p)).trans ht),
    hr.result.symm ▸ ha⟩

theorem theorem3 (hp : Kernel p) :
    ∃ (a : Network) (C A : ℕ), a.wired = true ∧ a.emits = true ∧
      ∀ {n : ℕ} (X : Instance (Fin n)) {ε : ℚ}, 0 < ε → ε ≤ 1 →
        let I := endpoints X
        let J := Height.input X ε
        let L := inputLength I + inputLength J
        let d := ⌈1/ε⌉₊
        let T := C * 2^(2^(A*d*(d.log2+1))) * (L+1)*((L+1).log2+2)^306
        let r := a.run I J T
        r.ok = true ∧ r.time ≤ T ∧
          ∃ (e : ℤ) (y : Fin n → ℕ) (H : ℝ), r.out = e :: output y ∧
            (∀ i, y i ≤ 64*n^2*d) ∧ X.Approx (1+ε) (fun i => (2:ℝ)^e * y i) H := by
  refine ⟨Network.algorithm p,66048*coefficient (rate p),exponent,
    (Network.valid p).1,(Network.valid p).2,?_⟩
  intro n X ε he h1
  have hh := machine hp X he h1
  dsimp only [duration,time] at hh
  rw [← mul_assoc 66048,← mul_assoc 66048,← mul_assoc 66048] at hh
  exact hh

end DSA.RAM.Peak.Pipeline.Bank
