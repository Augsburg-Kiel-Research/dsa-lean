/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.BitGeneral
public import DSA.Hardness.SourceSAT
public import CslibFrontier.Logics.Propositional.CNF.ModelCount

@[expose] public section

/-!
# Relating the two SAT size parameters

The reduction uses the clause count after conversion to width three,
padded to at least two. The native size also charges variable names
once per distinct name and literal positions once per occurrence.
Taking a finite maximum over possible padded sizes avoids requiring
a monotone running time.
-/

namespace DSA.Hardness.Bit
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open TimeTransfer Filter Asymptotics Finset
open Triples.ClauseInput (inputSize inputSize_bounds)

def nativeSize (φ : CNF ℕ) := φ.numVars + φ.length + φ.vars.length

theorem inputSize_native (φ : CNF ℕ) :
    2 ≤ inputSize φ ∧ inputSize φ ≤ max 2 (nativeSize φ) := by
  obtain ⟨hl,hu⟩ := inputSize_bounds φ
  unfold nativeSize
  omega

variable {T : Time} {u : ℕ → ℝ} {a p : ℝ}

private def enlarge (T : Time) : Time :=
  fun S n => (Icc 2 (max 2 S)).sup (fun j => T j n)

private theorem enlarge_decides (h : Decides SAT encCNF inputSize T) :
    Decides SAT encCNF nativeSize (enlarge T) := by
  obtain ⟨c,t,s,hc,hm⟩ := h
  refine ⟨c,t,s,fun φ => (hc φ).trans ?_,hm⟩
  have cmp : T (inputSize φ) (encCNF φ).length ≤
      enlarge T (nativeSize φ) (encCNF φ).length :=
    Finset.le_sup (f := fun j => T j (encCNF φ).length) (mem_Icc.mpr (inputSize_native φ))
  exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr cmp) (Nat.cast_nonneg _)) le_rfl

private theorem enlarge_exp (h : HasExponent T u) :
    ∃ K : ℕ → ℕ, (∀ S, 2 ≤ K S ∧ K S ≤ max 2 S) ∧
      HasExponent (enlarge T) (fun S => |u (K S)|) := by
  have ne (S : ℕ) : (Icc 2 (max 2 S)).Nonempty :=
    ⟨2,mem_Icc.mpr ⟨le_rfl,le_max_left _ _⟩⟩
  have pick (S : ℕ) : ∃ k ∈ Icc 2 (max 2 S), ∀ j ∈ Icc 2 (max 2 S), |u j| ≤ |u k| :=
    exists_max_image _ (fun j => |u j|) (ne S)
  choose K lower upper using pick
  obtain ⟨m,hm⟩ := h
  refine ⟨K,fun S => mem_Icc.mp (lower S),m,fun S n => ?_⟩
  obtain ⟨j,hj,eq⟩ := exists_mem_eq_sup _ (ne S) (fun j => T j n)
  rw [enlarge,eq]
  exact (hm j n).trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le one_le_two ((le_abs_self _).trans (upper S j hj)))
    (by positivity))

theorem power_bound (hp : 0 ≤ p) (hu : u =O[atTop] power p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |u n| ≤ B * (max 1 (n : ℝ))^p := by
  obtain ⟨K,hK,b⟩ := hu.exists_pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp b.bound
  obtain ⟨L,hL⟩ := ((Finset.range N).finite_toSet.image (fun i => |u i|)).bddAbove
  have hm := hK.le.trans (le_max_left K L)
  refine ⟨max K L,hm,fun n => ?_⟩
  by_cases hn : N ≤ n
  · have cmp := hN _ hn
    rw [power,Real.norm_eq_abs, Real.norm_of_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg _) p)] at cmp
    exact cmp.trans (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow (by positivity) (le_max_right _ _) hp) (by positivity) hm)
  · have small : |u n| ≤ L := hL ⟨n,Finset.mem_range.mpr (by omega),rfl⟩
    exact small.trans ((le_max_right _ _).trans
      (le_mul_of_one_le_right hm (Real.one_le_rpow (le_max_left _ _) hp)))

private theorem enlarge_big (hp : 0 ≤ p) (ht : BigTime T (power p)) :
    BigTime (enlarge T) (power p) := by
  obtain ⟨u,hu,ht⟩ := ht
  obtain ⟨K,hK,h⟩ := enlarge_exp ht
  obtain ⟨B,hB,hb⟩ := power_bound hp hu
  refine ⟨_,IsBigO.of_bound B ?_,h⟩
  filter_upwards [eventually_ge_atTop (2:ℕ)] with S hS
  have le : max 1 (K S : ℝ) ≤ S := by
    exact_mod_cast (show max 1 (K S) ≤ S from by have := hK S; omega)
  rw [Real.norm_of_nonneg (abs_nonneg _),power,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact (hb _).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) le hp) hB)

theorem native_weak (h : Weak (Decides SAT encCNF nativeSize)) :
    Weak (Decides SAT encCNF inputSize) := by
  obtain ⟨p,hp,h₁,hard⟩ := h
  exact ⟨p,hp,h₁,fun _ hd ht => hard _ (enlarge_decides hd) (enlarge_big hp.le ht)⟩

theorem native_log (ha : 0 ≤ a) (h : LogHard (Decides SAT encCNF nativeSize) a) :
    LogHard (Decides SAT encCNF inputSize) a := by
  rintro T hd ⟨u,hu,ht⟩
  obtain ⟨K,hK,hT⟩ := enlarge_exp ht
  have peak : PeakBound K 0 := by
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [eventually_ge_atTop (2:ℕ)] with S hS
    refine ⟨(hK S).1,?_⟩
    simp only [quasi, Real.rpow_zero, one_mul,mul_one]
    exact Nat.cast_le.mpr ((hK S).2.trans (max_le hS le_rfl))
  have cmp := peak.little (a := a) (by simpa using ha) (by simpa using hu : u =o[atTop] scaled (0+a))
  exact h _ (enlarge_decides hd) ⟨_,cmp.abs_left,hT⟩

end DSA.Hardness.Bit
