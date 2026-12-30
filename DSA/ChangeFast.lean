/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeMain
public import DSA.FastQueue

@[expose] public section

/-!
# Choosing the least scale and specializing the queue reduction

The search receives only its ordinary inputs and the grid parameter.
The weighted property is used solely in the approximation argument.
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {X : Instance ι} {y : ι → ℝ} {S A : Finset ι}
    {w v : ι → ι → ℝ} {B H : ℝ} {i j : ι}


def order (a : ℚ) (b : ℕ) :=
  max ⌈(256*((b:ℚ)+1)/a)^2⌉₊ ⌈16/(a*Box.rho 1)⌉₊

theorem order_spec {a : ℚ} {b s : ℕ} : order a b ≤ s ↔
    (256*((b:ℚ)+1)/a)^2 ≤ s ∧ 16/(a*Box.rho 1) ≤ s := by
  rw [order,max_le_iff,Nat.ceil_le,Nat.ceil_le]

theorem order_pos {a : ℚ} (ha : 0 < a) (b : ℕ) : 0 < order a b :=
  lt_of_lt_of_le (Nat.ceil_pos.mpr (div_pos (by decide)
    (mul_pos ha (Box.rho_pos (by decide : (0:ℚ) < 1))))) (le_max_right _ _)

def scale {p : Params} {L : ℕ} (hL : 0 < L) (b : ℕ) (hm : p.M = L*(order p.a b)^4) :
    Scale p (order p.a b) b :=
  ⟨L,hL,hm,(order_spec.mp le_rfl).1,(order_spec.mp le_rfl).2⟩

def coefficient := ⌈16/Box.rho 1⌉₊

def polynomial (b k : ℕ) := (256*(b+1)*128*k)^2 + coefficient*128*k

theorem order_bound {ε : ℚ} (he : 0 < ε) (b : ℕ) :
    order (ε/128) b ≤ polynomial b ⌈1/ε⌉₊ := by
  let k := ⌈1/ε⌉₊
  have hk : 1/ε ≤ (k:ℚ) := Nat.le_ceil _
  have hr := Box.rho_pos (by decide : (0:ℚ) < 1)
  apply order_spec.mpr
  unfold polynomial
  change _ ≤ (↑((256*(b+1)*128*k)^2 + coefficient*128*k : ℕ):ℚ) ∧ _
  push_cast
  constructor
  · have hh : 256*((b:ℚ)+1)/(ε/128) ≤ 256*((b:ℚ)+1)*128*k := by
      rw [show 256*((b:ℚ)+1)/(ε/128) = 256*((b:ℚ)+1)*128*(1/ε) by ring]
      exact mul_le_mul_of_nonneg_left hk (by positivity)
    apply le_trans (pow_le_pow_left₀ (by positivity) hh 2)
    exact le_add_of_nonneg_right (by positivity)
  · apply le_trans _ (le_add_of_nonneg_left (sq_nonneg _))
    rw [show 16/(ε/128*Box.rho 1) = 16/Box.rho 1*128*(1/ε) by field_simp]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by norm_num)) hk
      (by positivity) (by positivity)

theorem weighted_good [Fintype ι] {p : Params} {s b : ℕ} {q : Scale p s b}
    (hx : X.peak = 1) (hy : X.Optimal y H) (h : q.Weighted X y) : Good p X := by
  intro T ht
  have hh : 1 ≤ H := by simpa [hx] using hy.1.peak_le
  apply (Scale.weighted hy.1 hh h).trans
  exact mul_le_mul (by linarith [Scale.a_pos p]) (hy.2 _ ht) hy.1.nonneg
    (by linarith [Scale.a_pos p])

open Queue.Global Reduction

theorem fast_two_slots {n : ℕ} [Nonempty (Fin n)] (X : Instance (Fin n))
    {ε : ℚ} (he : 0 < ε) (h1 : ε ≤ 1) {L : ℕ} (hL : 0 < L) (b : ℕ) :
    ∃ (m : ℕ) (Z : Instance (Fin m)) (tag : Fin m → Label) (_ : Nonempty (Fin m)),
      m ≤ n^2 ∧ construct (request X (ε/4)) = Machine.rows Z ∧
      identify (request X (ε/4)) = List.ofFn tag ∧
      (univ.image tag).card ≤ queueBound (Rounding.accuracy (ε/4)) ∧
      let hm : 0 < L*(order (ε/128) b)^4 :=
        Nat.mul_pos hL (pow_pos (order_pos (by positivity) b) 4)
      let p := parameters he h1 hm tag
      let q := scale (p := p) hL b rfl
      p.M ≤ L*(polynomial b ⌈1/ε⌉₊)^4 ∧
      ∃ (R : Queues (normalize Z) p (Keys tag)) (A : ℚ) (y : Fin m → ℚ),
        R.tag = key tag ∧ R.search (List.finRange m) = some (A,y) ∧
        ((∃ v H, (normalize Z).Optimal v H ∧ q.Weighted (normalize Z) v) →
          ∃ (z : Fin n → ℚ) (B : ℝ),
            restore (request X (ε/4),List.ofFn fun i => Z.peak*y i) = List.ofFn z ∧
            X.Approx (1+ε) (fun i => (z i : ℝ)) B) := by
  obtain ⟨m,Z,tag,hn,hm,hc,hi,hq,hs⟩ := fastqueue X he h1
  let hv : 0 < L*(order (ε/128) b)^4 :=
    Nat.mul_pos hL (pow_pos (order_pos (by positivity) b) 4)
  obtain ⟨R,A,z,ht,hz,_,hr⟩ := hs hv
  refine ⟨m,Z,tag,hn,hm,hc,hi,hq,Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (order_bound he b) 4),R,A,z,ht,hz,?_⟩
  rintro ⟨v,H,hy,h⟩
  exact hr (weighted_good (normalized Z) hy h)

end
end DSA.Batch.Change
