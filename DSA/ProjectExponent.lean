/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectSize

@[expose] public section

namespace DSA.Project.Code

/-! A uniform exponent for the bounded-reuse sweep.
All ceilings are bounded using integral majorants. -/

namespace Bound

theorem inv_b : Bound false (fun p => 1/p.b) := by
  have hh : Bound false (fun _ => 128) := by simpa using constant (t := false) 128
  refine ((hh.mul (q.add one)).mul inv_eps).cong fun p => ?_
  dsimp only [Params.b]
  rw [div_div_eq_mul_div]
  ring

theorem r : Bound false (fun p => (p.r:ℚ)) := by
  refine ((q.mul inv_b).cong (g := fun p => (p.q:ℚ)/p.b) (fun p => ?_)).ceil
  ring

theorem order : Bound false (fun p => (Box.order p.b:ℚ)) := by
  have hh : Bound false (fun _ => 32) := by simpa using constant (t := false) 32
  refine ((hh.mul inv_b).cong (g := fun p => 32/p.b) (fun p => ?_)).ceil
  ring

theorem inv_eta : Bound false (fun p => 1/p.η) := by
  have hh : Bound false (fun _ => 10) := by simpa using constant (t := false) 10
  have hm := (((two (t := false)).mul (hh.pow 13)).mul (order.pow 7)).mul inv_b
  refine ((four.mul inv_b).mul hm).cong fun p => ?_
  dsimp only [Params.η,Box.rho]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring

theorem U : Bound false (fun p => (p.U:ℚ)) := by
  simpa only [Params.U,Nat.cast_add,Nat.cast_ofNat] using two.add inv_eta.ceil

theorem G : Bound false (fun p => (p.G:ℚ)) := by
  have hh : Bound false (fun p => 4*(p.U:ℚ)/(p.b*p.η)) := by
    refine (((four.mul U).mul inv_b).mul inv_eta).cong fun p => ?_
    rw [div_mul_eq_div_div]
    ring
  exact hh.ceil

theorem C : Bound false (fun p => (p.C:ℚ)) := by
  simpa only [Params.C,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using
    (four.mul q).mul ((two.mul r).add one)

theorem J : Bound false (fun p => (p.J:ℚ)) := by
  have hh : Bound false (fun p => 4*(p.q:ℚ)*p.C^2/p.η) := by
    refine (((four.mul q).mul (C.pow 2)).mul inv_eta).cong fun p => ?_
    ring
  exact hh.ceil

theorem N : Bound true (fun p => (p.N:ℚ)) := by
  have h := ((two.mul G).lift.add (((two.mul q).mul G).lift.mul C.qpow)).mul (four.mul J).qpow
  simpa only [Params.N,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] using h

theorem inv_tau : Bound true (fun p => 1/p.τ) := by
  have hh : Bound true (fun _ => 1000) := by simpa using constant (t := true) 1000
  refine (((hh.mul (N.pow 2)).mul (inv_b.pow 2).lift).mul inv_eta.lift).cong fun p => ?_
  dsimp only [Params.τ]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring

theorem inv_h : Bound true (fun p => 1/p.h) := by
  simpa only [Params.h,div_pow,one_pow] using inv_tau.pow 40

theorem inv_g : Bound true (fun p => 1/p.g) := by
  refine (inv_b.lift.mul inv_h).cong fun p => ?_
  dsimp only [Params.g]
  rw [div_mul_eq_div_div]
  ring

end Bound

def live (p : Params) := ⌈2/p.h⌉₊
def grid (p : Params) := ⌈4/p.g⌉₊
def needed (p : Params) := (grid p^2+1)*(live p+1)
def pad (A q d : ℕ) := 2 ^ ((2*q*d)^(A*q))

theorem enough : ∃ A : ℕ, 0 < A ∧ ∀ p : Params, needed p ≤ base p ^ (A*p.q) := by
  have hl : Bound true (fun p => (live p:ℚ)) := by
    refine ((Bound.two.mul Bound.inv_h).cong (g := fun p => 2/p.h) (fun p => ?_)).ceil
    ring
  have hg : Bound true (fun p => (grid p:ℚ)) := by
    refine ((Bound.four.mul Bound.inv_g).cong (g := fun p => 4/p.g) (fun p => ?_)).ceil
    ring
  have hh : Bound true (fun p => (needed p:ℚ)) := by
    simpa only [needed,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one] using
      ((hg.pow 2).add Bound.one).mul (hl.add Bound.one)
  obtain ⟨A,hA⟩ := hh
  refine ⟨A+1,Nat.succ_pos _,fun p => ?_⟩
  have hg := (hA p).2
  change (needed p:ℚ) ≤ (base p:ℚ)^(A*p.q) at hg
  have h : needed p ≤ base p ^ (A*p.q) := by exact_mod_cast hg
  exact h.trans (Nat.pow_le_pow_right (by have := two_base p;omega)
    (Nat.mul_le_mul_right _ (Nat.le_succ _)))

theorem authorization {A : ℕ} (p : Params) (h : needed p ≤ base p ^ (A*p.q))
    {C : ℕ} (hc : C ≤ grid p^2) :
    (C+1)^live p ≤ pad A p.q (d p) ∧ C ≤ pad A p.q (d p) := by
  have h1 : C+1 ≤ 2^(grid p^2+1) :=
    (Nat.succ_le_succ hc).trans Nat.lt_two_pow_self.le
  have h2 := Nat.pow_le_pow_left h1 (live p)
  rw [← pow_mul] at h2
  have h3 : (grid p^2+1)*live p ≤ needed p := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have he : C ≤ needed p := hc.trans
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  exact ⟨h2.trans (Nat.pow_le_pow_right (by decide) (h3.trans h)),
    (he.trans h).trans Nat.lt_two_pow_self.le⟩

theorem q_le_pad {A : ℕ} (p : Params) (h : 0 < A) : p.q ≤ pad A p.q (d p) :=
  ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (q_base p)).trans
    ((Nat.le_self_pow (Nat.mul_pos h p.hq).ne' _).trans Nat.lt_two_pow_self.le)

end DSA.Project.Code
