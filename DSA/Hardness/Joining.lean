/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Loss
public import DSA.Hardness.Parity

@[expose] public section

/-!
# Quantitative loss for the explicit family

The prefix uses units of size 2. The tests use heights 3 and 4.
This module proves the counting and averaging steps. Constructing the
sequence of queue instances and proving the required observations for
the unsplit instance are separate geometric obligations.
-/

namespace DSA.Hardness.Joining

variable {m q z ℓ L K D : ℕ}

/-- The observations at the smaller scale. A successful test contributes
a triple. At most D rooms fail at each of at most 55L full slots. -/
def Counts (v : Fin 3 → Fin m → Fin q) (L z ℓ D : ℕ) : Prop :=
  ∃ (u e : ℕ → ℕ) (R : ℕ) (M : Finset (Fin m)),
    u z + 3 * e z = 0 ∧
    (∀ i, z ≤ i → i < ℓ → ∃ fr fb : ℕ,
      u (i+1) ≤ 3 * (u i + 2 * e i + 3 * fr + fb) ∧
      e (i+1) ≤ e i + 2 * fr + 2 * fb ∧
      fr * (2 * 3^(ℓ-i-1)) ≤ 5 * D ∧ fb * (2 * 3^(ℓ-i-1)) ≤ 5 * D) ∧
    R ≤ u ℓ + e ℓ + D ∧ (∀ g, Set.InjOn (v g) ↑M) ∧ q ≤ M.card + R + (42*L+13)*D

/-- An absolute lower bound written without division. -/
theorem excess {v : Fin 3 → Fin m → Fin q}
    (hm : 4 ≤ m) (ht : 2*m-1 = 3^ℓ)
    (hL : L = Nat.clog 2 m) (hz : z = max 1 (Nat.clog 3 L))
    (hK : K = 14*(2*m-1))
    (loss : ∀ M : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑M) → M.card + m/4 ≤ q)
    (obs : 7 * 3^z * D < K → Counts v L z ℓ D) :
    K ≤ 928 * 28 * (L * D) := by
  obtain ⟨hzℓ,hℓL,hr⟩ := level_bounds (by omega) ht hL hz
  have pos : 0 < L := hL.symm ▸ Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < m)
  by_cases sm : 7 * 3^z * D < K
  · obtain ⟨u,e,R,M,h0,step,hR,hM,hq⟩ := obs sm
    have H := ternary_levels (Φ := fun i => u i + 3 * e i) (b := 2) (D := D) hzℓ
      (fun i hi hi' => by
        obtain ⟨_,_,hu,he,hf,hb⟩ := step i hi hi'
        exact exposed_step hu he hf hb)
    simp only [h0,zero_mul,zero_add] at H
    have h₁ := Nat.mul_le_mul_right (120*D) (show ℓ-z ≤ L by omega)
    rw [← Nat.mul_assoc L 120 D, Nat.mul_comm L 120, Nat.mul_assoc 120] at h₁
    have h₂ : D ≤ L*D := Nat.le_mul_of_pos_left D pos
    have h₃ := loss M hM
    rw [Nat.add_mul, Nat.mul_assoc] at hq
    have h₄ : m ≤ 8*(m/4) := by omega
    omega
  · have h := Nat.mul_le_mul_right D hr
    rw [Nat.mul_assoc] at h sm
    omega

/-- A large cumulative increase forces one large step. We need no
monotonicity of the intermediate optimum values. -/
theorem one_step (A : ℕ → ℕ) (c n : ℕ) (hn : 0 < n)
    (h : K + c * A 0 ≤ c * A n) :
    ∃ i < n, K + n*c*A i ≤ n*c*A (i+1) := by
  by_contra! hno
  have bound (j : ℕ) (hj : j ≤ n) : n*c*A j ≤ j*K + n*c*A 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have := ih (by omega)
      have := hno j hj
      rw [Nat.succ_mul]
      omega
  have h' := Nat.mul_le_mul_left n h
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc] at h'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hprev := bound j (by omega)
  have htop := hno j (by omega)
  rw [show j.succ = j + 1 from rfl] at hprev htop
  rw [Nat.succ_mul j K, show j.succ = j + 1 from rfl] at h'
  omega

/-- A single family works for all candidate sequences. The hypotheses
on the heights of the first and last instances are explicit. Repeating
a height allows fewer than eight nonempty classes. -/
theorem obstruction (hm : 4 ≤ m) (ht : 2*m-1 = 3^ℓ)
    (hL : L = Nat.clog 2 m) (hz : z = max 1 (Nat.clog 3 L))
    (hK : K = 14*(2*m-1)) :
    ∃ (q : ℕ) (v : Fin 3 → Fin m → Fin q) (w : Fin m → ℕ),
      q ≤ m ∧ (∀ i, 1 ≤ w i ∧ w i ≤ 2) ∧
      (∀ g x, (∑ i, if v g i = x then w i else 0) = 2) ∧
      ∀ (A : ℕ → ℕ) (D : ℕ), A 0 = K → A 8 = K+D →
        (7 * 3^z * D < K → Counts v L z ℓ D) →
        ∃ i < 8, K + 8*(928*28*L)*A i ≤ 8*(928*28*L)*A (i+1) := by
  obtain ⟨q,v,w,hq,hw,cover,loss⟩ := Parity.obstruction m
  refine ⟨q,v,w,hq,hw,cover,fun A D h0 h8 obs => one_step A _ _ (by decide) ?_⟩
  have h := excess hm ht hL hz hK loss obs
  rw [h0,h8,Nat.mul_add,Nat.add_comm]
  exact Nat.add_le_add_left (by rw [Nat.mul_assoc (928*28) L D]; exact h) _

end DSA.Hardness.Joining
