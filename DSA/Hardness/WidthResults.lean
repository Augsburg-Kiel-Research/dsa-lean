/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.WidthScale
public import DSA.Hardness.WidthBenchmark
public import DSA.Hardness.JoinResults

@[expose] public section

/-!
# Exponential width for consecutive batches

One normalized split instance and one partition work simultaneously
for the entire indicated range of positive integer widths. The
accuracy can be chosen below any prescribed positive real number.
-/

namespace DSA.Hardness.Joining.Width
open Join Join.Copies

variable {ι κ : Type} [Fintype ι] [Fintype κ] {m ℓ L z : ℕ}

def Obstruction (a : ℚ) (Q : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (Y : Instance I) (qs : List (List I)),
    Y.peak = 1 ∧ opt Y = 1 ∧ Queue.Partition Y qs ∧ qs.length ≤ Q ∧
    ∀ b : Batch.Params, b.a = a → b.Q = Q →
      (b.M : ℝ) ≤ 2 ^ ((xi : ℝ)/(a : ℝ)) → 1+5*(a : ℝ) < Batch.benchmark b Y

theorem of_halves (p : Family m ℓ L z) (hL : 160 ≤ L) {X : Instance ι}
    {tag : ι → κ} {init : κ → ℕ} (h : Halves X tag init)
    (peak : X.peak = K m) (fit : opt (refineBy X tag init) ≤ K m)
    (labels : Fintype.card κ ≤ 26*L)
    (gap : (1+1/(14280*(L : ℝ)))*K m ≤ opt X) : Obstruction (accuracy L) (26*L) := by
  have pos : 0 < K m := by unfold K; have := p.size; omega
  obtain ⟨eq₁,eq₂⟩ := Halves.normalized_unit pos peak fit
  obtain ⟨qs,part,size⟩ := (h.normalized_compatible pos).partition
  refine ⟨Copy tag init,inferInstance,_,qs,eq₁,eq₂,part,size.trans_le labels,?_⟩
  intro b ha hq limit
  have cut := bound_params p hL b ha hq (by rw [ha]; exact limit)
  rw [← ha]
  exact h.width b pos peak (by rw [hq]; exact labels) (by rw [ha,twenty]; exact gap) cut

theorem for_family (p : Family m ℓ L z) (hL : 160 ≤ L) :
    Obstruction (accuracy L) (26*L) := by
  obtain ⟨q,v,W,hq,hw,⟨plan⟩,bad⟩ := Family.data m
  let P := (front ℓ z).P
  let C := suffix v W L p.pos
  have large : ∀ j, 6 ≤ P.height j := Two.prefix_min _ _
  have low : ∀ i, 3 ≤ C.tape.height i ∧ C.tape.height i ≤ 4 :=
    Two.compile_bounds (Two.program v W L) q 3 p.pos (by decide)
  have hc : Queue.Compatible C.tape.input (C.queueTag 3) :=
    Two.queues (Two.program v W L) q 3 p.pos (by decide)
  obtain ⟨init,split,hopt⟩ := splice_bisection P C.tape (C.queueTag 3) large low hc
  have labels := Prefix.queue_count p.standard.size p.ternary p.bits p.start (by decide : 0 < 2)
  have fit : (P.bisect C.tape).Feasible (K m : ℝ) :=
    Two.bisect_feasible (L := L) plan p.pos _ _ p.width
  have gap := p.unsplit_gap hq hw bad (opt_feasible _)
  exact of_halves p hL split (p.unsplit_peak hw) (hopt.trans (opt_le fit)) labels gap

theorem exponential (ε : ℝ) (hε : 0 < ε) :
    ∃ (a : ℚ) (Q : ℕ), 0 < a ∧ (a : ℝ) < ε ∧ a ≤ 1/100 ∧ 0 < Q ∧
      (Q : ℚ) ≤ 1/a ∧ Obstruction a Q := by
  obtain ⟨_,_,L,_,p,hL,h₀,h₁,hq⟩ := small_family_real ε hε
  exact ⟨accuracy L,26*L,h₀,h₁,accuracy_le p.standard.pos,by omega,hq,for_family p hL⟩

end DSA.Hardness.Joining.Width
