/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinCopies
public import DSA.BatchSearch

@[expose] public section

/-!
# Transport a fractional comparison to identical copies

Equal fractions preserve every simultaneous load on the nose.
Singleton fibers outside the fractional set retain their actual
addresses and their mutual separation.
-/
namespace DSA.Join.Copies
open Finset Batch
open scoped Classical
noncomputable section

variable {ι κ ρ : Type} [Fintype ι] [Fintype ρ] {X : Instance ι}
    {tag : ι → κ} {e : κ → ℕ} {S : Finset ι} {W H Z : ℝ}

def distribute (w : ι → Option ρ → ℝ) (i : Copy tag e) (r : Option ρ) :=
  w i.1 r / 2^e (tag i.1)

omit [Fintype ρ] in
theorem distributed (w : ι → Option ρ → ℝ) {S' : Finset (Copy tag e)}
    (hs : ∀ i, i ∈ S' ↔ i.1 ∈ S) (r : Option ρ) (t : ℚ) :
    atTime (refineBy X tag e) S' (distribute w) r t = atTime X S w r t := by
  have he (i : Copy tag e) : i ∈ active (refineBy X tag e) S' t ↔
      i.1 ∈ S ∧ X.Active i.1 t := by rw [active,mem_filter,hs]; rfl
  have heq : active (refineBy X tag e) S' t =
      univ.filter (fun i : Copy tag e => i.1 ∈ S ∧ X.Active i.1 t) := by
    ext i; simp [he]
  have heq' : active X S t = univ.filter (fun i => i ∈ S ∧ X.Active i t) := by
    ext i; simp [active]
  unfold atTime
  rw [heq,heq',sum_filter,sum_filter,Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ S ∧ X.Active i t
  · simp [distribute,hi,mul_div_cancel₀ _ (show (2:ℝ)^e (tag i) ≠ 0 by positivity)]
  · simp [hi]

theorem copy_comparison (C : Comparison X S W H Z ρ) {S' : Finset (Copy tag e)}
    (hs : ∀ i, i ∈ S' ↔ i.1 ∈ S) (he : ∀ i ∉ S, e (tag i) = 0) :
    Nonempty (Comparison (refineBy X tag e) S' W H Z ρ) := by
  have outside (i : Copy tag e) (hi : i ∉ S') : i.1 ∉ S :=
    fun hu => hi ((hs i).mpr hu)
  have hh (i : Copy tag e) (hi : i ∉ S') :
      (refineBy X tag e).height i = X.height i.1 := by
    simp [refineBy,each,he i.1 (outside i hi)]
  refine ⟨C.height,C.cost,C.windows,C.width,C.start,C.wide,C.valid,C.apart,
    fun i => C.address i.1,?_,?_,?_,distribute C.share,⟨?_,?_,?_⟩,?_,?_⟩
  · intro i hi
    rw [hh i hi]
    exact C.bounds _ (outside i hi)
  · intro i hi j hj hn hm
    rw [hh i hi,hh j hj]
    apply C.big _ (outside i hi) _ (outside j hj) _ hm
    rintro eq
    apply hn
    rcases i with ⟨i,u⟩
    rcases j with ⟨j,v⟩
    change i = j at eq
    subst j
    have hu := he i (outside _ hi)
    have h₁ := u.isLt
    have h₂ := v.isLt
    have hp : 2^e (tag i) = (1:ℕ) := by rw [hu,pow_zero]
    exact congrArg (Sigma.mk i) (Fin.ext (by omega))
  · intro i hi r t ht hr
    rw [hh i hi]
    exact C.free _ (outside i hi) r t ht hr
  · intro i hi r
    exact div_nonneg (C.portions.nonneg _ ((hs i).mp hi) r) (by positivity)
  · intro i hi
    unfold distribute
    simp only [div_eq_mul_inv]
    rw [← sum_mul,C.portions.sum _ ((hs i).mp hi)]
    simp [refineBy,each,div_eq_mul_inv]
  · intro i hi r hr
    exact C.portions.allowed _ ((hs i).mp hi) r
      (pos_of_mul_pos_left (show 0 < C.share i.1 (some r) * ((2:ℝ)^e (tag i.1))⁻¹ by
        rwa [← div_eq_mul_inv]) (by positivity))
  · intro r t
    rw [distributed _ hs]
    exact C.rooms r t
  · intro t
    rw [distributed _ hs]
    exact C.extra t

end
end DSA.Join.Copies
