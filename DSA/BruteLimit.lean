/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BruteGrowth

@[expose] public section

namespace DSA.Brute
open Machine Machine.SweepTape

/-! The two last events certify which key the actual sweep stores.
The first event among these two retains a complete set of distinct
permutation keys. The final event has an empty list of future jobs. -/

variable {n m : ℕ}

theorem last_events (X : Instance (Fin n)) (G : Sweep.Layout (Fin n) m) (cap pad : ℕ)
    (hn : 2 ≤ n) (seen : List (Fin n)) (j : Fin n)
    (hs : X.arrivals (List.finRange n) = seen.reverse ++ [j]) :
    let s := program X G cap pad (List.finRange n)
    s.2.length = n ∧ ∃ pre e z, s.2 = pre ++ [e,z] ∧
      e.2 = [item X j] ∧ z.2 = [] ∧ pre.length+2 = n := by
  have he : (X.arrivals (List.finRange n)).length = n :=
    (X.arrivals_perm _).length_eq.trans List.length_finRange
  have hl : (events X G cap (X.arrivals (List.finRange n))).length = n :=
    (events_length ..).trans he
  refine ⟨hl,?_⟩
  cases seen with
  | nil => simp [hs] at he;omega
  | cons i ys =>
    have h : X.arrivals (List.finRange n) = ys.reverse ++ [i,j] := by simp [hs]
    have hd := events_cut X G cap ys.reverse [i,j]
    rw [← h,events,events,events] at hd
    let es := events X G cap (X.arrivals (List.finRange n))
    refine ⟨es.take ys.reverse.length,(candidates X G cap i,[item X j]),(candidates X G cap j,[]),?_,rfl,rfl,?_⟩
    · exact (List.take_append_drop ys.reverse.length es).symm.trans
        (congrArg (es.take ys.reverse.length ++ ·) hd)
    change es.length = n at hl
    have hh := congrArg List.length h
    simp only [he,List.length_append,List.length_cons,List.length_nil] at hh
    rw [List.length_take,hl]
    omega

def LargeRun (s : Input) (n b : ℕ) :=
  s.2.length = n ∧ ∃ pre e z, s.2 = pre ++ [e,z] ∧ pre.length+2 = n ∧
    z.2 = [] ∧ e.2.length = 1 ∧
    b ≤ ((penultimate s).map (key e.2)).toFinset.card ∧
    n.factorial ≤ (penultimate s).length

theorem factorial_run {ε : ℚ} (hε : 0 < ε) (hn : 2 ≤ countJobs (Sweep.D ε)) :
    let n := countJobs (Sweep.D ε)
    LargeRun (first (input ε (family n))) n n.factorial := by
  obtain ⟨seen,j,hs,h⟩ := many_states hε
  obtain ⟨hl,pre,e,z,he,hj,hz,hp⟩ := last_events _ (G := Address.layout (Parameters.Trial.degree_large hε)
      (trial (Parameters.Trial.degree_large hε)).rounded)
    (cap := Address.cap (Sweep.D ε))
    (pad := Padding.pad Parameters.Trial.searchExponent (Rounding.accuracy ε)) hn seen j hs
  dsimp only
  rw [first_eq hε] at h ⊢
  refine ⟨hl,pre,e,z,he,hp,hz,by rw [hj];rfl,?_,h.trans (states_le ..)⟩
  rw [hj]
  exact h

theorem inverse {d : ℕ} (_hd : 0 < d) :
    Rounding.accuracy (1/d) = d ∧ Sweep.D (1/d) = 1024*d := by
  simp [Rounding.accuracy,Sweep.D]

theorem large_run {d : ℕ} (hd : 0 < d) :
    LargeRun (first (input (1/d) (family (jobs d)))) (jobs d) (2^(2^rate d)) := by
  have hh : 2 ≤ jobs d := by
    refine le_trans ?_ (log_lower hd)
    rw [pow_succ']
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have he : countJobs (Sweep.D (1/d)) = jobs d := congrArg countJobs (inverse hd).2
  have h := factorial_run (ε := 1/d) (by positivity) (hh.trans_eq he.symm)
  dsimp only at h
  rw [he] at h
  obtain ⟨hl,pre,e,z,hs,hp,hz,hj,hk,hm⟩ := h
  exact ⟨hl,pre,e,z,hs,hp,hz,hj,(state_bound hd).trans hk,hm⟩


/-- The state-retaining sweep has a doubly exponential table already
on a binary-encoded first trial of singly exponential input size.
The stored keys are counted immediately before the final arrival,
since the implemented merge forgets every key after that arrival. -/
theorem brutelimit (d : ℕ) (hd : 0 < d) :
    let n := jobs d
    let X := family n
    let w := input (1/d) X
    Rounding.accuracy (1/d) = d ∧ X.peak = n ∧
    X.Optimal (fun i => (i.val:ℝ)) n ∧
    w.length ≤ n*(32*n.log2+160) ∧ w.length ≤ 2^(7208960010*rate d) ∧
    LargeRun (first w) n (2^(2^rate d)) ∧
    ∀ f : LocalSolver, ∃ tail, attempts f (assemble Tiny.solve) (initial w) =
      emit f (initial w) (run (first w)) ++ tail :=
  ⟨(inverse hd).1,peak _,optimal _,length_input hd (enough_jobs hd),encoding_bound hd,
    large_run hd,fun f => first_attempt f _⟩

end DSA.Brute
