/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.JoinHalvesStep

@[expose] public section

/-!
# Rescaling the chosen pairs to unit requests

Both instances have exactly the same peak. The cardinality bound
counts every label, including the queues in the unchanged prefix.
-/

namespace DSA.Hardness.Joining
open Join Join.Copies Finset
open scoped Classical

def PairGain (N L : ℕ) : Prop :=
  ∃ (I J A : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype A)
    (X : Instance I) (Y : Instance J) (f : I → J) (t : J → A) (a : A),
    Operation X Y f t a 1 ∧ (∃ j, t j = a) ∧ Fintype.card A ≤ 26*L ∧
    X.peak = Y.peak ∧ (N : ℚ)/2 ≤ X.peak ∧ X.peak ≤ N ∧
    opt X + (X.peak : ℝ)/(114240*L) ≤ opt Y

namespace Halves

variable {ι κ : Type} [Fintype ι] [Fintype κ] {X : Instance ι}
    {tag : ι → κ} {init e g : κ → ℕ} (p : Halves X tag init) {N L : ℕ}

omit [Fintype κ] in
private theorem rescale {x : ℚ} (hx : 0 < x) (peak : X.peak = N)
    (gain : opt (refineBy X tag e) + (N : ℝ)/(114240*L) ≤ opt (refineBy X tag g)) :
    opt (normalized X tag e hx) + ((normalized X tag e hx).peak : ℝ)/(114240*L) ≤
      opt (normalized X tag g hx) := by
  rw [normalized_opt,normalized_opt,normalized_peak,peak,Rat.cast_div,Rat.cast_natCast,
    div_right_comm (N : ℝ), ← add_div]
  exact div_le_div_of_nonneg_right gain (Rat.cast_nonneg.mpr hx.le)

include p in
theorem gain (labels : Fintype.card κ ≤ 26*L) (hn : 0 < N) (hl : 0 < L)
    (peak : X.peak = N) (fit : opt (refineBy X tag init) ≤ N)
    (gap : (1+1/(14280*(L : ℝ)))*N ≤ opt X) : PairGain N L := by
  let A := (N : ℝ)/(114240*L)
  have pa : 0 < A := by unfold A; positivity
  have large : opt (refineBy X tag init) + 8*A ≤ opt X := by
    refine le_trans ?_ gap
    rw [add_mul,one_mul]
    exact add_le_add fit (by unfold A; field_simp; norm_num)
  have enough : opt (refineBy X tag init) + ((∑ r, init r : ℕ):ℝ)*A ≤ opt X :=
    le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by exact_mod_cast p.total) pa.le)) large
  obtain ⟨e,g,i,he,hs,inc⟩ := p.large_step pa le_rfl enough (by linarith)
  have hx := each_pos X tag e i
  have op := p.operation he hs
  obtain ⟨lo,hi,_⟩ := p.shortest he hs
  refine ⟨_,_,_,inferInstance,inferInstance,inferInstance,_,_,_,_,_,op,
    ⟨⟨i,⟨0,by positivity⟩⟩,rfl⟩,labels,?_,?_,?_,rescale hx peak inc⟩
  · rw [normalized_peak,normalized_peak]
  · rw [normalized_peak,peak]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hx hi
  · rw [normalized_peak,peak]
    exact div_le_self (Nat.cast_nonneg _) (by linarith)

end Halves
end DSA.Hardness.Joining
