/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinShortLayout
public import DSA.JoinOrders

@[expose] public section

/-!
# From a placement to two recorded insertion orders

Both orders use the same set of central addresses. Their pair of
records determines the original permutation, since we have labeled
the requests by the first order.
-/

namespace DSA.Join.Short
open Gaps

variable {n s D A U : ℕ} (σ : Equiv.Perm (Fin n)) (hs : 0 < s)

theorem table (hp : opt (joined σ hs) ≤ ((n+D:ℕ) : ℝ)) :
    ∃ x : Fin n → ℕ, OrderFits x 2 D ∧ OrderFits (x ∘ σ) s D := by
  classical
  obtain ⟨y,hy⟩ := opt_feasible (joined σ hs)
  have he : (joined σ hs).Integral width := fun _ => rfl
  let z := fun i => ⌊y i⌋₊
  let x := fun i => z (.inl i)
  have hv := he.floor (hy.mono hp) Finset.univ.toList
  rw [Nat.floor_natCast] at hv
  have ht (i : Job n s) : z i + width i ≤ n+D := hv.1 i (by simp)
  have sep (i j : Job n s) (hn : i ≠ j) (t : ℕ)
      (hi : (joined σ hs).Active i t) (hj : (joined σ hs).Active j t) :
      z i + width i ≤ z j ∨ z j + width j ≤ z i :=
    hv.2 i (by simp) j (by simp) hn ((joined σ hs).meet_of_active hi hj)
  have inj : Function.Injective x := by
    intro i j h
    by_contra hn
    have hh : x i + 1 ≤ x j ∨ x j + 1 ≤ x i :=
      sep _ _ (by simpa using hn) _ (central σ hs i) (central σ hs j)
    omega
  have bound (i : Fin n) : x i < n+D := ht (.inl i)
  refine ⟨x,⟨inj,bound,?_⟩,⟨inj.comp σ.injective,fun i => bound (σ i),?_⟩⟩
  · intro i hi
    let j : Fin n := ⟨i,hi⟩
    let p : Fin ((n-i)/2) → Job n s := fun u => .inr (.inl ⟨j,u⟩)
    have hj (u) : (joined σ hs).Active (p u) i := by
      rw [active]; simp [p,j,first,last]
    refine ⟨fun u => z (p u),fun u => ht (p u),?_,?_⟩
    · intro u v hn
      exact sep _ _ (by simpa [p] using hn) _ (hj u) (hj v)
    · rintro u q hl hu ⟨k,hk,hq⟩
      have ha : (joined σ hs).Active (.inl k) i := by
        rw [active]; simp only [first,last,Sum.elim_inl]; omega
      have hh : z (p u) + 2 ≤ x k ∨ x k + 1 ≤ z (p u) :=
        sep _ _ (by simp [p]) _ (hj u) ha
      dsimp only at hl hu
      omega
  · intro i hi
    let j : Fin n := ⟨i,hi⟩
    let p : Fin ((n-i)/s) → Job n s := fun u => .inr (.inr ⟨j,u⟩)
    have hj (u) : (joined σ hs).Active (p u) (2*n-i:ℕ) := by
      rw [active]; simp [p,j,first,last]
    refine ⟨fun u => z (p u),fun u => ht (p u),?_,?_⟩
    · intro u v hn
      exact sep _ _ (by simpa [p] using hn) _ (hj u) (hj v)
    · rintro u q hl hu ⟨k,hk,hq⟩
      have ha : (joined σ hs).Active (.inl (σ k)) (2*n-i:ℕ) := by
        rw [active]; simp only [first,last,Sum.elim_inl,Equiv.symm_apply_apply]; omega
      have hh : z (p u) + s ≤ (x ∘ σ) k ∨ (x ∘ σ) k + 1 ≤ z (p u) :=
        sep _ _ (by simp [p]) _ (hj u) ha
      dsimp only at hl hu
      omega

theorem count_orders (hu : 1 ≤ U) (hn : n ≤ A*U) (h₂ : D+2 ≤ A) (ha : D+s ≤ A)
    (hp : ∀ σ : Equiv.Perm (Fin n), opt (joined σ hs) ≤ ((n+D:ℕ) : ℝ)) :
    n.factorial ≤ (4^(n+D) * U^((n+D)/2) * (2*A)^n) *
      (4^(n+D) * U^((n+D)/s) * (2*A)^n) := by
  choose x h₁ h₃ using fun σ => table σ hs (hp σ)
  let W := fun r => words r A U n (start (n+D))
  let p := fun σ => (⟨List.ofFn (x σ),recorded (by decide : 0 < 2) hn h₂ (h₁ σ)⟩ : ↥(W 2))
  let q := fun σ => (⟨List.ofFn (x σ ∘ σ),recorded hs hn ha (h₃ σ)⟩ : ↥(W s))
  have hi : Function.Injective (fun σ => (p σ,q σ)) := by
    intro σ τ he
    obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
    have h₄ : x σ = x τ := List.ofFn_injective (congrArg Subtype.val he₁)
    have h₅ : x σ ∘ σ = x τ ∘ τ := List.ofFn_injective (congrArg Subtype.val he₂)
    rw [h₄] at h₅
    exact Equiv.ext fun i => (h₁ τ).inj (congrFun h₅ i)
  have h := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_perm,Fintype.card_fin,Fintype.card_prod,Fintype.card_coe,Fintype.card_coe] at h
  exact h.trans (Nat.mul_le_mul (start_count (by decide) hu _ _) (start_count hs hu _ _))

end DSA.Join.Short
