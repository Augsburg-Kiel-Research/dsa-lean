/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ThreePaddingGap

@[expose] public section

/-!
# Disjoint copies for short formulas

Each copy has its own variables, so the occurrence bound is unchanged.
Every assignment restricts to assignments on the individual copies.
The number of violated clauses is the sum of their violation counts.
The number of copies needed to absorb the additive constant depends
only on the gap and the occurrence bound.
-/

namespace DSA.Hardness.Triples
open Finset

variable {M V n b : ℕ} {β : ℝ} {F : Formula M V}

namespace Formula

def replicate (F : Formula M V) (n : ℕ) : Formula (n*M) (n*V) where
  var i :=
    let c := finProdFinEquiv.symm i.1
    finProdFinEquiv (c.1,F.var (c.2,i.2))
  want i := F.want ((finProdFinEquiv.symm i.1).2,i.2)

def slice (a : Fin (n*V) → Bool) (k : Fin n) (v : Fin V) :=
  a (finProdFinEquiv (k,v))

@[simp] theorem replicate_var (F : Formula M V) (k : Fin n) (c : Fin M) (j : Fin 3) :
    (F.replicate n).var (finProdFinEquiv (k,c),j) = finProdFinEquiv (k,F.var (c,j)) := by
  simp only [replicate,Equiv.symm_apply_apply]

@[simp] theorem replicate_want (F : Formula M V) (k : Fin n) (c : Fin M) (j : Fin 3) :
    (F.replicate n).want (finProdFinEquiv (k,c),j) = F.want (c,j) := by
  simp only [replicate,Equiv.symm_apply_apply]

theorem replicate_bounded (hb : F.Bounded b) (n : ℕ) : (F.replicate n).Bounded b := by
  intro x
  obtain ⟨⟨k,v⟩,rfl⟩ := (@finProdFinEquiv n V).surjective x
  let embed (i : Occ M) : Occ (n*M) := (finProdFinEquiv (k,i.1),i.2)
  refine (card_le_card ?_).trans (card_image_le (f := embed) |>.trans (hb v))
  rintro ⟨d,j⟩ hd
  obtain ⟨⟨r,c⟩,rfl⟩ := (@finProdFinEquiv n M).surjective d
  have he := (mem_filter.mp hd).2
  rw [replicate_var] at he
  obtain ⟨rfl,hv⟩ := Prod.mk.inj (finProdFinEquiv.injective he)
  exact mem_image.mpr ⟨(c,j),mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩

theorem replicate_yes {a : Fin V → Bool} (ha : F.Satisfies a) (n : ℕ) :
    (F.replicate n).Satisfies (fun x => a (finProdFinEquiv.symm x).2) := by
  intro d
  obtain ⟨⟨k,c⟩,rfl⟩ := (@finProdFinEquiv n M).surjective d
  obtain ⟨j,hj⟩ := ha c
  exact ⟨j,by simp [hj]⟩

theorem satisfies_slice {a : Fin (n*V) → Bool} (ha : (F.replicate n).Satisfies a)
    (k : Fin n) : F.Satisfies (slice a k) := by
  intro c
  obtain ⟨j,hj⟩ := ha (finProdFinEquiv (k,c))
  exact ⟨j,by simpa only [replicate_var,replicate_want,slice] using hj⟩

theorem replicate_sat_iff (F : Formula M V) (hn : 0 < n) :
    (∃ a, (F.replicate n).Satisfies a) ↔ ∃ a, F.Satisfies a :=
  ⟨fun ⟨_,ha⟩ => ⟨_,satisfies_slice ha ⟨0,hn⟩⟩,
    fun ⟨_,ha⟩ => ⟨_,replicate_yes ha n⟩⟩

theorem replicate_violated (F : Formula M V) (a : Fin (n*V) → Bool) :
    ((F.replicate n).violated a).card = ∑ k : Fin n, (F.violated (slice a k)).card := by
  simp only [violated,card_eq_sum_ones,sum_filter]
  rw [← Equiv.sum_comp (@finProdFinEquiv n M),Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => sum_congr rfl fun c _ => ?_
  simp only [replicate_var,replicate_want,slice]
  congr 1

theorem replicate_bad (bad : ∀ a, β*M ≤ (F.violated a).card) (n : ℕ)
    (a : Fin (n*V) → Bool) :
    β*(n*M : ℕ) ≤ ((F.replicate n).violated a).card := by
  rw [replicate_violated,Nat.cast_sum]
  have h := sum_le_sum (s := univ) (fun k _ => bad (slice a k))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [Nat.cast_mul,mul_left_comm]
  exact h

end Formula

namespace ThreePadding

/-- A fixed repetition count for the entire gap promise. -/
noncomputable def repeats (β : ℝ) (b : ℕ) : ℕ :=
  ⌈(2*1976 : ℝ)/(fraction β 32 b*21)⌉₊

theorem repeats_pos (hβ : 0 < β) (b : ℕ) : 0 < repeats β b := by
  have := fraction_pos hβ (by decide : 0 < 32) b
  exact Nat.ceil_pos.mpr (by positivity)

theorem repeats_large (hM : 0 < M) (hβ : 0 < β) (b : ℕ) :
    2*1976 ≤ fraction β 32 b * rows (repeats β b * M) := by
  have hg := fraction_pos hβ (by decide : 0 < 32) b
  have le : 21*repeats β b ≤ rows (repeats β b * M) :=
    (Nat.mul_le_mul_left 21 (Nat.le_mul_of_pos_right _ hM)).trans
      (row_bounds (Nat.mul_pos (repeats_pos hβ b) hM)).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) hg.le)
  rw [Nat.cast_mul,Nat.cast_ofNat,← mul_assoc,mul_comm (fraction β 32 b*21)]
  exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)

theorem repeated_deficit (hM : 0 < M) (hb : F.Bounded b) (hβ : 0 < β)
    (bad : ∀ a, β*M ≤ (F.violated a).card) :
    let n := repeats β b
    ∀ B : Finset (Fin (rows (n*M))),
      (∀ g, Set.InjOn (values (extra (n*M)) (F.replicate n) g) ↑B) →
        fraction β 32 b * rows (n*M) ≤ ((6*(n*M)+extra (n*M) - B.card : ℕ) : ℝ) :=
  deficit (Nat.mul_pos (repeats_pos hβ b) hM) (Formula.replicate_bounded hb _)
    hβ (Formula.replicate_bad bad _)

/-- Repetition absorbs the additive loss for every nonempty formula.
The peak remains linear in the original number of clauses. -/
theorem repeated_peak (hM : 0 < M) (hβ : 0 < β) (b : ℕ) :
    peak (repeats β b * M) ≤ (1024*repeats β b)*M := by
  rw [Nat.mul_assoc]
  exact (peak_bounds (Nat.mul_pos (repeats_pos hβ b) hM)).2

theorem repeated_gap {I : Type} [Fintype I] {P : Prefix I} {H : ℝ}
    (hM : 0 < M) (hb : F.Bounded b) (hβ : 0 < β)
    (bad : ∀ a, β*M ≤ (F.violated a).card)
    (pk : P.input.peak = peak (repeats β b * M))
    (read : let n := repeats β b
      ∀ D : ℕ, ∀ y, P.Packed y (peak (n*M)+D) →
        ∃ A : Finset (Fin (rows (n*M))),
          (∀ g, Set.InjOn (values (extra (n*M)) (F.replicate n) g) ↑A) ∧
          6*(n*M)+extra (n*M) ≤ A.card + 299*side (n*M)*D + 1976)
    (hf : P.input.Feasible H) :
    let K := peak (repeats β b * M)
    K+fraction β 32 b/2392 * Real.sqrt K ≤ H := by
  have pos := side_ge (Nat.mul_pos (repeats_pos hβ b) hM)
  exact packing_gap (by omega) (rows_eq (repeats β b * M)) rfl pk
    (repeated_deficit hM hb hβ bad) read (repeats_large hM hβ b) hf

end ThreePadding
end DSA.Hardness.Triples
