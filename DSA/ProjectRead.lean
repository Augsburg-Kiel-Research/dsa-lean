/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectExponent
public import DSA.SweepMenuCost
public import DSA.BoxMachine

@[expose] public section

namespace DSA.Project.Code

/-! The precision and the depth are read in binary. During the
parameter computation we only need a unary exponent for q, obtained
by taking the minimum with the generated padding. -/

open Machine Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

namespace Raw

abbrev Pair := ℕ × ℚ
abbrev code := encProd encUnary encRat

def b (x : Pair) := x.2 / (128 * ((x.1:ℚ)+1))
def r (x : Pair) := ⌈(x.1:ℚ)/b x⌉₊
def η (x : Pair) := b x * Box.rho (b x) / 4
def U (x : Pair) := 2 + ⌈1/η x⌉₊
def G (x : Pair) := ⌈4*(U x:ℚ)/(b x*η x)⌉₊
def C (x : Pair) := 4 * x.1 * (2*r x+1)
def J (x : Pair) := ⌈4*(x.1:ℚ)*C x^2/η x⌉₊
def N (x : Pair) := (2*G x + 2*x.1*G x*C x^x.1) * (4*J x)^x.1
def τ (x : Pair) := b x^2*η x / (1000 * (N x:ℚ)^2)
def g (x : Pair) := b x*τ x^40

theorem q_time : ComputableInPolyTime Prod.fst code encNat :=
  unary_to_binary.comp (fst _ _)

theorem b_time : ComputableInPolyTime b code encRat :=
  rat_div' (snd _ _) (rat_mul' (const 128) (rat_add' (rat_natCast.comp q_time) (const 1)))

theorem r_time : ComputableInPolyTime r code encNat :=
  Boxing.ceil_time.comp (rat_div' (rat_natCast.comp q_time) b_time)

theorem eta_time : ComputableInPolyTime η code encRat :=
  rat_div' (rat_mul' b_time (Boxing.rho_time.comp b_time)) (const 4)

theorem U_time : ComputableInPolyTime U code encNat :=
  binary_add' (const 2) (Boxing.ceil_time.comp (rat_div' (const 1) eta_time))

theorem G_time : ComputableInPolyTime G code encNat :=
  Boxing.ceil_time.comp (rat_div' (rat_mul' (const 4) (rat_natCast.comp U_time))
    (rat_mul' b_time eta_time))

theorem C_time : ComputableInPolyTime C code encNat :=
  binary_mul' (binary_mul' (const 4) q_time)
    (binary_add' (binary_mul' (const 2) r_time) (const 1))

theorem J_time : ComputableInPolyTime J code encNat :=
  Boxing.ceil_time.comp (rat_div'
    (rat_mul' (rat_mul' (const 4) (rat_natCast.comp q_time))
      (rat_pow' (rat_natCast.comp C_time) (const 2))) eta_time)

theorem N_time : ComputableInPolyTime N code encNat :=
  binary_mul' (binary_add' (binary_mul' (const 2) G_time)
    (binary_mul' (binary_mul' (binary_mul' (const 2) q_time) G_time)
      (binary_pow' C_time (fst _ _))))
    (binary_pow' (binary_mul' (const 4) J_time) (fst _ _))

theorem tau_time : ComputableInPolyTime τ code encRat :=
  rat_div' (rat_mul' (rat_pow' b_time (const 2)) eta_time)
    (rat_mul' (const 1000) (rat_pow' (rat_natCast.comp N_time) (const 2)))

theorem g_time : ComputableInPolyTime g code encRat :=
  rat_mul' b_time (rat_pow' tau_time (const 40))

theorem tau_eq (p : Params) : τ (p.q,p.ε) = p.τ := rfl
theorem g_eq (p : Params) : g (p.q,p.ε) = p.g := rfl

end Raw

end DSA.Project.Code
