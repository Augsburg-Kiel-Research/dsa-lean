/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectJoin
public import DSA.Propagation

@[expose] public section

namespace DSA.Project
open Finset
open scoped Classical
noncomputable section

/-! The three resources at a node are address width, number of rooms
and peak sent to overflow. The last resource is additive over siblings.
Very narrow nodes spend no width on rooms. -/

variable {F A B T K S : Finset Seg} {R I J : Seg} {C : Finset ℚ} {p : Params} {k : ℕ}

namespace Params

def stretch (p : Params) (k : ℕ) := (1+3*p.b)^k
def budget (p : Params) (k : ℕ) := (4*p.J)^k
def tip (p : Params) := p.b / p.N
def loss (p : Params) (k : ℕ) (I : Seg) :=
  ((k:ℚ)+1)*p.b*width I + p.budget k*p.tip

theorem tip_pos (p : Params) : 0 < p.tip := div_pos p.bp (Nat.cast_pos.mpr p.Np)
theorem stretch_one (p : Params) (k : ℕ) : 1 ≤ p.stretch k :=
  one_le_pow₀ (by linarith [p.bp])
theorem stretch_mono (p : Params) : Monotone p.stretch :=
  fun _ _ h => pow_le_pow_right₀ (by linarith [p.bp]) h
theorem budget_pos (p : Params) (k : ℕ) : 0 < p.budget k :=
  Nat.pow_pos (Nat.mul_pos (by decide) p.Jp)

theorem loss_tip (p : Params) (k : ℕ) (hr : Proper R) : p.tip ≤ p.loss k R := by
  have h : p.tip ≤ p.budget k*p.tip :=
    le_mul_of_one_le_left p.tip_pos.le (by exact_mod_cast p.budget_pos k)
  exact h.trans (le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by positivity) p.bp.le) hr.width.le))

theorem stretch_step (p : Params) (ht : Tiling R C T) (hk : K ⊆ T) (k : ℕ) :
    p.stretch k*total K + (1+p.b)*(total (T \ K)+p.b*width R) ≤
      p.stretch (k+1)*width R := by
  have he := total_split ht hk
  have hK := total_nonneg ht hk
  have hU := total_nonneg ht (sdiff_subset (s := T) (t := K))
  have hs := p.stretch_one k
  have hb : (1+p.b) ≤ 2 := by linarith [p.b1]
  have hw : 0 ≤ width R := he ▸ add_nonneg hK hU
  have h1 := mul_le_mul_of_nonneg_left (show total (T \ K) ≤ width R by linarith) p.bp.le
  have h2 := mul_le_mul_of_nonneg_right hb (mul_nonneg p.bp.le hw)
  have h3 := mul_le_mul_of_nonneg_right hs (mul_nonneg p.bp.le hw)
  have h4 := mul_le_mul_of_nonneg_right hs hU
  have h5 := congrArg (fun x => p.stretch k*x) he
  rw [show p.stretch (k+1) = p.stretch k*(1+3*p.b) from pow_succ _ _]
  linarith

theorem charge (p : Params) (ht : Tiling R C T) (hk : K ⊆ T) (k : ℕ)
    (d : Seg → ℕ) (hd : ∀ I ∈ K, d I + 1 ≤ k)
    (hn : ∑ I ∈ K, p.budget (d I) ≤ p.budget k) :
    (∑ I ∈ K, p.loss (d I) I) + p.b * width R ≤ p.loss k R := by
  have h0 := total_nonneg ht (sdiff_subset (s := T) (t := K))
  have hw : total K ≤ width R := by linarith [total_split ht hk]
  have hh : ∑ I ∈ K, (((d I:ℚ)+1)*p.b*width I) ≤ k*p.b*width R := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hw
      (mul_nonneg (Nat.cast_nonneg _) p.bp.le))
    rw [total,mul_sum]
    exact sum_le_sum fun I hi => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hd _ hi) p.bp.le) (ht.valid _ (hk hi)).width.le
  have h' : (∑ I ∈ K, (p.budget (d I):ℚ)) ≤ p.budget k := by exact_mod_cast hn
  simp only [loss,sum_add_distrib,← sum_mul]
  linarith [mul_le_mul_of_nonneg_right h' p.tip_pos.le]

end Params

theorem Valid.contains {k : ℕ} (h : Valid F R.1 R.2 k) (hi : I ∈ F) : Contains R I :=
  ⟨(h.1 _ hi).1,(h.1 _ hi).2.2⟩

theorem Valid.proper {k : ℕ} (h : Valid F R.1 R.2 k) (hi : I ∈ F) : Proper I :=
  (h.1 _ hi).2.1

theorem Protected.clean (h : Protected F S A B R.1 R.2 p.q p.r p.b)
    (hi : I ∈ F \ (A ∪ B)) {x : ℚ} (hx : x ∈ endpoints A) : ¬ inside I x := by
  rcases mem_union.mp hx with hx|hx <;> obtain ⟨J,hj,rfl⟩ := mem_image.mp hx
  · exact fun g => h.safe J hj _ hi (.inl g)
  exact fun g => h.safe J hj _ hi (.inr g)

theorem Valid.starts (h : Valid F R.1 R.2 p.q) (hr : Proper R)
    (hs : S ⊆ F) (hw : ∀ I ∈ S, p.η*width R ≤ width I) :
    S.card*p.η ≤ (p.q:ℚ) := by
  have hh := (sum_le_sum hw).trans ((h.subset hs).sum_width (le_of_lt hr))
  rw [sum_const,nsmul_eq_mul,← mul_assoc] at hh
  exact le_of_mul_le_mul_right hh hr.width

theorem within_valid (hv : Valid F R.1 R.2 k) (I : Seg) :
    Valid (within F I) I.1 I.2 k := by
  refine ⟨?_,(hv.subset (within_sub F I)).2⟩
  intro J hj
  have hs := within_fits F I _ hj
  exact ⟨hs.1,hv.proper (within_sub _ _ hj),hs.2⟩

end
end DSA.Project
