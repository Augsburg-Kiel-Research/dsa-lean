/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepOuter

@[expose] public section

/-!
# Reduction to the two boxing routines and the comparison lemma

The two routines have ordinary polynomial time contracts. They use
neither padding nor the comparison. The remaining geometric hypothesis
concerns only the existence of comparison assignments on feasible trials.
-/
namespace DSA.Machine.SweepTape

open DSA.Parameters DSA.Parameters.Trial
open Turing.MultiTapeTM

variable {f : LocalSolver} {g : Compressor} {n : ℕ} (X : Instance (Fin n)) {ε : ℚ}

theorem make_trials [Nonempty (Fin n)] (hf : LocalSpec f) (hg : CompressionSpec g)
    (hε : 0 < ε) (h1 : ε ≤ 1) :
    ∃ make : ℚ → Sweep.Trial (Fin n),
      (∀ H (T : Parameters.Trial X (Sweep.D ε) H), T.Prepared (make H)) ∧
      ∀ H, X.peak ≤ H → once f g (paddedRows X ε) H =
        (((make H).execute ε (error (Sweep.D ε)) (tau (Sweep.D ε)) H).map
          (fun v => List.ofFn v.2)).toList := by
  classical
  have hex (H : ℚ) : ∃ q, ∀ T : Parameters.Trial X (Sweep.D ε) H,
      T.Prepared q ∧ once f g (paddedRows X ε) H =
        ((q.execute ε (error (Sweep.D ε)) (tau (Sweep.D ε)) H).map
          (fun v => List.ofFn v.2)).toList := by
    by_cases h : Parameters.Trial X (Sweep.D ε) H
    · obtain ⟨P,hm,hp⟩ := hg X hε h1 H h
      exact ⟨P.trial hε H,fun _ => ⟨hp,once_eq hf hm hp⟩⟩
    · obtain ⟨P,_⟩ := hg X hε h1 X.peak ⟨degree_large hε,X.peak_pos,le_rfl⟩
      exact ⟨P.trial hε H,fun T => (h T).elim⟩
  choose make hm using hex
  exact ⟨make,fun H T => (hm H T).1,
    fun H le => (hm H ⟨degree_large hε,X.peak_pos.trans_le le,le⟩).2⟩

theorem attempts_correct [Nonempty (Fin n)] (hf : LocalSpec f) (hg : CompressionSpec g)
    (hε : 0 < ε) (h1 : ε ≤ 1) (hr : RankedComparison X ε) :
    ∃ (y : Fin n → ℚ) (C : ℚ), (attempts f g (paddedRows X ε)).head? = some (List.ofFn y) ∧
      X.Approx (1+ε) (fun i => (y i : ℝ)) C := by
  obtain ⟨make,hm,he⟩ := make_trials X hf hg hε h1
  obtain ⟨C,y,h,hy⟩ := search_from_ranked X hε make hm hr
  refine ⟨y,C,?_,hy⟩
  unfold Sweep.search at h
  rw [attempts_eq X he,h]
  rfl

def Comparison : Prop :=
  ∀ {n : ℕ} [Nonempty (Fin n)] (X : Instance (Fin n)) {ε : ℚ},
    0 < ε → ε ≤ 1 → RankedComparison X ε

theorem algorithm_correct (hf : LocalSpec f) (hg : CompressionSpec g) (hr : Comparison) :
    Correct (algorithm f g) := by
  intro k X ε hε h1
  rw [algorithm_input]
  have hl : (paddedRows X ε).2.2.length = k := by simp [paddedRows,rows]
  cases k with
  | zero =>
    refine ⟨fun _ => 0,0,?_,⟨⟨by simp,?_,?_,?_⟩,?_⟩,?_⟩
    · simp [answer,hl,output]
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · rintro T ⟨_,hT⟩
      rw [Rat.cast_zero]
      exact mul_nonneg (by positivity) hT.nonneg
    · intro _ i; exact Fin.elim0 i
  | succ k =>
    obtain ⟨y,C,he,hy⟩ := attempts_correct X hf hg hε h1 (hr X hε h1)
    obtain ⟨z,hz,ha,hi⟩ := finish_correct X hy
    refine ⟨z,C,?_,ha,hi⟩
    rw [answer,hl,ite_eq_right (Nat.succ_ne_zero _),List.headD_eq_head?_getD,he]
    exact congrArg outputCode hz

theorem unrestricted (hf : LocalSpec f) (hg : CompressionSpec g)
    (hft : ComputableInPolyTime f localCode (encList boundCode))
    (hgt : ComputableInPolyTime g dataCode packetCode) (hr : Comparison) :
    Unrestricted :=
  ⟨algorithm f g,algorithm_correct hf hg hr,algorithm_time hft hgt⟩

end DSA.Machine.SweepTape
