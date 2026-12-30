/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepSeatTrial

@[expose] public section

/-!
# Number of candidate extensions over the entire search

This bound includes rejected guesses and every extension of a reachable
key. The tape cost of producing and processing the records is separate.
-/
namespace DSA.Parameters.Trial
open Address Machine Rounding Finset

def activeBound (D : ℕ) := 2*tinyDen D (base D)
def searchExponent := 2*(1802240000+1)+2

theorem arity_le {D : ℕ} (hd : 1024 ≤ D) : cap D + 1 ≤ activeBound D ^ 2 + 1 := by
  let S := base D
  have hs : 0 < S := Address.base_pos hd
  have hc : 0 < Fintype.card (Choice D) := Fintype.card_pos_iff.mpr ⟨.inl none⟩
  have hp : precision D S ≤ tinyDen D S := Nat.le_self_pow (by decide : 40 ≠ 0) _
  have hx : destinations D S ≤ tinyDen D S :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by positivity) (count_pos hs (D+1)))).trans hp
  have hy : turns D ≤ tinyDen D S :=
    (Nat.le_mul_of_pos_left _ (show 0 < 10^5*S^2 by positivity)).trans
      ((Nat.le_mul_of_pos_right _ (destinations_pos D S)).trans hp)
  have ht := (destinations_pos D S).trans_le hx
  rw [cap,Nat.sub_add_cancel hc,choice_count,activeBound]
  apply (Nat.add_le_add hx (Nat.pow_le_pow_left (Nat.succ_le_succ hy) 2)).trans
  change tinyDen D S + (tinyDen D S + 1)^2 ≤ (2*tinyDen D S)^2 + 1
  nlinarith [Nat.mul_le_mul_left (tinyDen D S) ht]

def extensions {ι : Type} (P : Sweep.Trial ι) :=
  P.objects.trials (Sweep.checkStarts P.objects (P.layout.rules P.objects) P.cap) P.cap
    (P.objects.arrivals (List.finRange P.n)).reverse []

variable {ι : Type} [Fintype ι] {X : Instance ι} {ε H : ℚ}

theorem Prepared.test_budget {T : Trial X (Sweep.D ε) H} {P : Sweep.Trial ι}
    (h : T.Prepared P) (hε : 0 < ε) :
    extensions P ≤ Machine.budget searchExponent 1 1 (accuracy ε) (Fintype.card ι) := by
  have hh : activeBound (Sweep.D ε) ≤ single (1802240000 + 1) (accuracy ε) :=
    (Nat.mul_le_mul_left 2 (tiny_single (accuracy_pos hε))).trans (single_double _ _)
  have h₁ := Nat.pow_le_pow_left (arity_le T.large) (activeBound (Sweep.D ε))
  apply h.tests.trans
  apply (Nat.mul_le_mul_left _ h₁).trans
  exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (trial_bound hh _)

theorem cost_all (d n a : ℕ) (ha : 0 < a) :
    (Sweep.lastTrial n (1024*d) + 1) * Machine.budget a 1 1 d n ≤
      Machine.budget (a+1) 2 1025 d n := by
  let k := 2 ^ single a d
  have h₁ : Sweep.lastTrial n (1024*d) + 1 ≤ 1025*(d+1)*(n+1) := by
    unfold Sweep.lastTrial
    nlinarith [Nat.mul_le_mul_left d (Nat.log2_le_self n)]
  have h₂ : d+1 ≤ k := by
    have hh : d+1 ≤ single a d := le_trans (by omega : d+1 ≤ 2*(d+1))
      (Nat.le_self_pow (by positivity) _)
    exact hh.trans Nat.lt_two_pow_self.le
  have h₃ : k*k ≤ 2 ^ single (a+1) d := by
    unfold k
    rw [← pow_add, ← two_mul]
    exact Nat.pow_le_pow_right (by decide) (single_double _ _)
  rw [Machine.budget,one_mul,pow_one,Machine.budget]
  calc
    _ ≤ 1025*k*(n+1)*(k*(n+1)) :=
      Nat.mul_le_mul_right _ (h₁.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₂)))
    _ = 1025*(k*k*(n+1)^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₃)

theorem all_guesses [Nonempty ι] (hε : 0 < ε) (make : ℚ → Sweep.Trial ι)
    (ready : ∀ H (T : Trial X (Sweep.D ε) H), T.Prepared (make H)) :
    ∑ i ∈ range (Sweep.lastTrial (Fintype.card ι) (Sweep.D ε) + 1),
      extensions (make (Sweep.guess X (Sweep.D ε) i)) ≤
      Machine.budget (searchExponent+1) 2 1025 (accuracy ε) (Fintype.card ι) := by
  let n := Fintype.card ι
  let D := Sweep.D ε
  have bound (i : ℕ) (_ : i ∈ range (Sweep.lastTrial n D + 1)) :
      extensions (make (Sweep.guess X D i)) ≤ Machine.budget searchExponent 1 1 (accuracy ε) n := by
    have hl : X.peak ≤ Sweep.guess X D i := by
      simpa [Sweep.guess] using (Sweep.guess_mono X (D := D) (Nat.zero_le i))
    have ht : Trial X D (Sweep.guess X D i) :=
      ⟨degree_large hε,X.peak_pos.trans_le hl,hl⟩
    exact (ready _ ht).test_budget hε
  apply (sum_le_sum bound).trans
  rw [sum_const,card_range,smul_eq_mul]
  exact cost_all (accuracy ε) n searchExponent (by unfold searchExponent; omega)

end DSA.Parameters.Trial
