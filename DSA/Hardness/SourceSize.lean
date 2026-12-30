/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ClauseOutput

@[expose] public section

/-!
# Size of the explicit storage instance from a width-three CNF

The job count and every integer in the unfilled construction are
bounded by the peak. The estimate in terms of the clause count
allows the polynomial and near-linear size hypotheses to be used
independently of the gap promise.
-/

namespace DSA.Hardness.Triples

/-- All input fields for a prefix can be encoded using the same
bound as the job count and the peak. -/
structure SizeBound {ι : Type} [Fintype ι] (P : Prefix ι) (K : ℕ) : Prop where
  jobs : Fintype.card ι ≤ K
  horizon : P.T+1 ≤ K
  peak : P.input.peak = K
  low : 2 ≤ K

namespace SizeBound

variable {ι : Type} [Fintype ι] {P : Prefix ι} {K : ℕ} (h : SizeBound P K)
include h

theorem fields (i : ι) : P.start i < P.stop i ∧ P.stop i ≤ K ∧ 0 < P.height i ∧
    P.height i ≤ K := by
  refine ⟨P.valid i,(P.endBy i).trans h.horizon,P.pos i,?_⟩
  have le := P.input.height_le_peak i
  rw [h.peak,P.integral i,Nat.cast_le] at le
  exact le

end SizeBound

namespace Basic

def Dimensions {M V : ℕ} (F : Formula M V) (hM : 0 < M) :=
  SizeBound (output F hM) (peak M)

theorem dimensions {M V : ℕ} (F : Formula M V) (hM : 0 < M) :
    Dimensions F hM := by
  have p := scale hM
  obtain ⟨pos,low,lb,_,_⟩ := peak_bounds p.size p.bits p.peak
  obtain ⟨jobs,slots⟩ := counts F hM
  have h := p.levels
  have l := Nat.le_mul_of_pos_right (bits M) (show 0 < rows M by have := p.size; omega)
  have m := Nat.le_mul_of_pos_left (rows M) pos
  rw [Nat.mul_assoc] at lb
  refine ⟨jobs.le.trans ?_,slots.le.trans ?_,exact_peak _ hM,low⟩
  · rw [Nat.add_mul,Nat.mul_assoc]
    omega
  · rw [Nat.mul_assoc]
    omega

end Basic

namespace ClauseInput
open Cslib.Logic.PL

variable {φ : CNF ℕ} {S A L p : ℕ}

def Bounded (φ : CNF ℕ) (N : ℕ) :=
  Basic.Dimensions (source φ) (count_bounds φ).1 ∧ peak φ ≤ N

theorem Bounded.mono {M N : ℕ} (h : Bounded φ M) (le : M ≤ N) : Bounded φ N :=
  ⟨h.1,h.2.trans le⟩

theorem size_bound (φ : CNF ℕ) :
    let m := 63*((φ.length+1)*incidence)
    Bounded φ (1680*m*Nat.clog 2 m) := by
  intro m
  have h := count_bounds φ
  have hi : Basic.rows (count φ) ≤ m :=
    (Basic.row_bounds h.1).2.trans (Nat.mul_le_mul_left _ h.2)
  have hh : 1680*Basic.rows (count φ)*Basic.bits (count φ) ≤ 1680*m*Nat.clog 2 m :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) (Nat.clog_mono_right 2 hi)
  have s := Basic.scale h.1
  exact ⟨Basic.dimensions _ _,(peak_bounds s.size s.bits s.peak).2.2.2.1.trans hh⟩

theorem polynomial_count (hS : 2 ≤ S) (bound : φ.length ≤ L*(S+1)^p) :
    count φ ≤ S^(Nat.clog 2 ((L+1)*incidence) + 2*p) := by
  have sq : S+1 ≤ S^2 := by rw [pow_two]; nlinarith
  have pos : 0 < (S+1)^p := Nat.pow_pos (Nat.succ_pos S)
  calc
    _ ≤ (φ.length+1)*incidence := (count_bounds φ).2
    _ ≤ ((L+1)*(S+1)^p)*incidence := Nat.mul_le_mul_right _ (by rw [Nat.succ_mul];omega)
    _ = ((L+1)*incidence)*(S+1)^p := by ring
    _ ≤ 2^Nat.clog 2 ((L+1)*incidence)*(S^2)^p :=
      Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.pow_le_pow_left sq _)
    _ ≤ _ := by
      rw [pow_add,pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hS _)

def exponent (L p : ℕ) :=
  let e := Nat.clog 2 ((L+1)*incidence) + 2*p
  23 + e + e

/-- A uniform exponent for all inputs with `S ≥ 2`. -/
theorem polynomial (hS : 2 ≤ S) (bound : φ.length ≤ L*(S+1)^p) :
    Bounded φ (S^exponent L p) := by
  have hc := (count_bounds φ).1
  have s := Basic.scale hc
  exact ⟨Basic.dimensions _ _,polynomial_peak hS
    (polynomial_count hS bound) (Basic.row_bounds hc).2 s.size s.bits s.peak⟩

/-- If the PCP has only a power of a logarithm as overhead, the actual
job count, horizon and peak incur at most one more logarithm. -/
theorem near_linear (hS : 2 ≤ S) (bound : φ.length ≤ L*S*(Nat.clog 2 S)^p) :
    let c := 63*((L+1)*incidence)
    Bounded φ
      (1680*c*(Nat.clog 2 c+1+p)*S*(Nat.clog 2 S)^(p+1)) := by
  intro c
  let d := Nat.clog 2 S
  let m := 63*((φ.length+1)*incidence)
  let e := Nat.clog 2 c + 1 + p
  have hd : 0 < d := Nat.clog_pos (by decide) hS
  have h : m ≤ c*S*d^p := by
    have pos := Nat.mul_pos (by omega : 0 < S) (Nat.pow_pos hd (n := p))
    have bs : φ.length + 1 ≤ (L+1)*S*d^p := by
      change φ.length ≤ L*S*d^p at bound
      rw [Nat.succ_mul,Nat.add_mul]
      omega
    exact (Nat.mul_le_mul_left 63 (Nat.mul_le_mul_right incidence bs)).trans_eq (by
      unfold c
      ring)
  have he : Nat.clog 2 m ≤ e*d := by
    apply Nat.clog_le_of_le_pow
    have cle : Nat.clog 2 c ≤ Nat.clog 2 c*d := Nat.le_mul_of_pos_right _ hd
    have size : S ≤ 2^d := Nat.le_pow_clog (by decide) S
    calc
      _ ≤ c*S*d^p := h
      _ ≤ 2^(Nat.clog 2 c*d)*2^d*(2^d)^p := Nat.mul_le_mul
        (Nat.mul_le_mul ((Nat.le_pow_clog (by decide : 1 < 2) c).trans
          (Nat.pow_le_pow_right (by decide) cle)) size)
        (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = 2^(e*d) := by
        rw [← pow_mul,← pow_add,← pow_add,show Nat.clog 2 c*d+d+d*p = e*d by unfold e; ring]
  refine (size_bound φ).mono ?_
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 1680 h) he).trans_eq (by unfold e d; ring)

end ClauseInput
end DSA.Hardness.Triples
