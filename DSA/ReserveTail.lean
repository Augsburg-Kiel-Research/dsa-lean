/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveTests

/-!
# Threshold tails along a path

At a crossing from u < q to v ≥ q, count even points that freeze in the
current step if their old index is at least q. Until a crossing, use the
available width divided by the tail weight as a potential. Each test
allows an additive error, so the potential estimate telescopes.
-/

@[expose] public section

namespace DSA.Reserve

open Finset

variable {K X T : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {D : ℕ}

def potential (q : Fin D) (A : Fin D → K) :=
  ∑ u, if u < q then A u / weight u else 0

namespace Sample

variable (b : Sample K X T D) (q : Fin D)

def before (u : Fin D) (v : Option (Fin D)) : K :=
  if u < q then b.exposure u v / weight u else 0

def after (u : Fin D) : Option (Fin D) → K
  | none => 0
  | some v => if v < q then b.surviving u v / weight v else 0

def hit (u : Fin D) (v : Option (Fin D)) : K :=
  if u < q ∧ reaches q v then b.passing u v q else 0

/-- Newly counted width in one child. -/
def crossing := ∑ u, ∑ v, b.hit q u v

variable {b} {allowed : Fin D → X → Prop} {e : K}

theorem Tests.pair [Fintype X] (h : b.Tests allowed e) (he : 0 ≤ e)
    (u : Fin D) (v : Option (Fin D)) :
    b.after q u v + b.hit q u v / weight q ≤ b.before q u v + e / (D + 1 : K) := by
  have he' : (0 : K) ≤ e / (D + 1 : K) := by positivity
  by_cases hu : u < q
  · cases v with
    | none =>
      simpa [after, hit, before, hu, reaches] using h.passing_test u none q hu trivial
    | some v =>
      rcases lt_or_ge v q with hv | hv
      · simpa [after, hit, before, hu, reaches, hv, not_le.mpr hv] using h.survives he u v
      · simpa [after, hit, before, hu, reaches, hv, not_lt.mpr hv]
          using h.passing_test u (some v) q hu hv
  · cases v with
    | none => simpa [after, hit, before, hu] using he'
    | some v =>
      by_cases hv : v < q
      · have hz := h.ascending u v (lt_of_lt_of_le hv (le_of_not_gt hu))
        have hz' := le_antisymm ((h.surviving_le u v).trans_eq hz) (h.surviving_nn u v)
        simpa [after, hit, before, hu, hv, hz'] using he'
      · simpa [after, hit, before, hu, hv] using he'

variable [Fintype T] [Nonempty T]

omit [IsStrictOrderedRing K] in
theorem before_sum (b : Sample K X T D) :
    (∑ u, ∑ v, b.before q u v) = potential q b.step.source := by
  apply sum_congr rfl
  intro u _
  by_cases hu : u < q
  · simp only [before, hu, ite_true, Fintype.sum_option, Step.source, step,
      div_eq_mul_inv, ← sum_mul]
    rw [add_comm, add_mul]
  · simp [before, hu]

omit [IsStrictOrderedRing K] in
theorem after_sum (b : Sample K X T D) :
    (∑ u, ∑ v, b.after q u v) = potential q b.step.target := by
  simp only [Fintype.sum_option, after, zero_add]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  by_cases hv : v < q <;>
    simp [hv, Step.target, step, div_eq_mul_inv, ← sum_mul]

theorem Tests.increase [Fintype X] (h : b.Tests allowed e) (he : 0 ≤ e) :
    potential q b.step.target + b.crossing q / weight q ≤
      potential q b.step.source + (D : K) * e := by
  have hsum := sum_le_sum (s := univ) fun u _ =>
    sum_le_sum (s := univ) fun v _ => h.pair q he u v
  have hs : (D + 1 : K) ≠ 0 := by positivity
  simp only [sum_add_distrib, after_sum, before_sum, div_eq_mul_inv, ← sum_mul,
    sum_const, card_univ, Fintype.card_fin, Fintype.card_option, Nat.cast_add, Nat.cast_one,
    nsmul_eq_mul] at hsum
  rw [← div_eq_mul_inv, ← div_eq_mul_inv] at hsum
  apply hsum.trans
  apply add_le_add le_rfl
  apply le_of_eq
  field_simp

/-- One complete trace at a slot. The samples have a common slot type but
may evaluate their demands at different indices. -/
inductive Run [Fintype X] (allowed : Fin D → X → Prop) (e : K) :
    (Fin D → K) → List (Sample K X T D × T) → Prop
  | nil (A : Fin D → K) : Run allowed e A []
  | cons {b : Sample K X T D} {t : T} {tail : List (Sample K X T D × T)} :
      b.Tests allowed e → Run allowed e b.step.target tail →
        Run allowed e b.step.source ((b, t) :: tail)

def crossings (q : Fin D) : List (Sample K X T D × T) → K
  | [] => 0
  | (b, _) :: tail => b.crossing q + crossings q tail

variable [Fintype X] {A : Fin D → K} {path : List (Sample K X T D × T)}

theorem Run.chain (h : Run allowed e A path) (he : 0 ≤ e) :
    Chain allowed e A (path.map fun bt => bt.1.step) := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (hs.valid he) ih

theorem Run.telescope (h : Run allowed e A path) (he : 0 ≤ e)
    (hA : ∀ u, 0 ≤ A u) :
    crossings q path / weight q ≤ potential q A + (path.length : K) * D * e := by
  induction h with
  | nil =>
    simp only [crossings, zero_div, List.length_nil, Nat.cast_zero, zero_mul, add_zero]
    refine sum_nonneg fun u _ => ?_
    split
    · exact div_nonneg (hA u) (weight_pos u).le
    · exact le_rfl
  | @cons b t tail hb _ ih =>
    have ht := ih (fun u => sum_nonneg fun i _ => hb.surviving_nn i u)
    rw [crossings, add_div, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [hb.increase q he]

/-- At the initial threshold all points are counted at initialization. -/
def counted (q : Fin D) (path : List (Sample K X T D × T)) : K :=
  if q.val = 0 then 1 else crossings q path

variable {first : Fin D}

theorem potential_initial (first : Fin D) :
    potential q (initial first : Fin D → K) ≤ 1 / weight first := by
  rw [potential, sum_eq_single first]
  · have hpos := weight_pos (K := K) first
    simp only [initial]
    split
    · exact le_rfl
    · positivity
  · intro u _ hne
    simp [initial, hne]
  · simp

theorem cumulative_error (hf : first.val = 0) {S : K} (hS : (D : K) + 1 ≤ S)
    {n : ℕ} (hn : (n : K) ≤ S) :
    (n : K) * D * (1/S) ^ 4 ≤ 1 / weight first := by
  have hd := Nat.cast_nonneg (α := K) D
  have hs : 0 < S := by linarith
  have hd' : (D : K) ≤ S := by linarith
  have hw : weight first ≤ S * S := by
    simp only [weight, levels, hf, Nat.sub_zero]
    have hm := mul_le_mul hd' hS (by positivity) hs.le
    linarith [sq_nonneg S]
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (weight_pos first)]
  have hw' := mul_le_mul (mul_le_mul hn hd' hd hs.le) hw (weight_pos first).le (by positivity)
  exact hw'.trans (le_of_eq (by ring))

/-- The threshold tail estimate, including virtual crossings at the last
step before freezing. -/
theorem Run.tail (hf : first.val = 0) {S : K} (hS : (D : K) + 1 ≤ S)
    (hlen : (path.length : K) ≤ S)
    (h : Run allowed ((1/S) ^ 4) (initial first) path) :
    counted q path / weight q ≤ 2 / weight first := by
  have hs : 0 < S := lt_of_lt_of_le (by positivity) hS
  unfold counted
  split
  · rename_i hq
    have eq : q = first := Fin.ext (hq.trans hf.symm)
    rw [eq]
    exact div_le_div_of_nonneg_right (by norm_num) (weight_pos first).le
  · have ht := h.telescope q (by positivity) (by intro u; unfold initial; split <;> simp)
    apply ht.trans
    have h₁ := potential_initial (K := K) q first
    have h₂ := cumulative_error hf hS hlen
    apply (add_le_add h₁ h₂).trans
    rw [← add_div, one_add_one_eq_two]

end Sample

end DSA.Reserve
