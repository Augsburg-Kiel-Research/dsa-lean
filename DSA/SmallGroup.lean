/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallKeys

@[expose] public section

/-!
# Three successive groupings in band zero

For each m we carry and group by a. For each d we join the columns
with equal c and lift them by c. The final grouping by d has the same
output height in every class.
-/
namespace DSA.Box.Fine
open DSA.Small (domain factors interval)
open Algorithm (Trays)
open Finset

def fee (q : ℕ) (h : ℚ) (m : ℕ) :=
  price (q^3) * pair q h (endKey q m) (midKey q m)

def middleFee (q : ℕ) (h : ℚ) (d : ℕ) :=
  factor (q^3) * (∑ m ∈ byEnd q d, fee q h m) +
    ∑ _c ∈ factors q, price (q^3) * last q h d

def finalFee (q : ℕ) (h : ℚ) :=
  factor (q^3) * (∑ d ∈ endSet q, middleFee q h d) +
    ∑ _d ∈ endSet q, price (q^3) * height q h

def overall (p : ℕ) := factor p * (factor p * rate p)

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {q d c : ℕ} {h : ℚ} {xs : List ι}

def digit (X : Instance ι) (q : ℕ) (h : ℚ) (i : ι) := index q h (X.height i)
def middle (X : Instance ι) (q : ℕ) (h : ℚ) (i : ι) := midKey q (digit X q h i)
def outer (X : Instance ι) (q : ℕ) (h : ℚ) (i : ι) := endKey q (digit X q h i)

def columns (X : Instance ι) (q : ℕ) (h : ℚ) (d c : ℕ) (xs : List ι) :=
  collect (indices q d c) fun m =>
    column X (q^3) h (entry q h m) (firstKey q m) (part xs (digit X q h) m)

def row (X : Instance ι) (q : ℕ) (h : ℚ) (d : ℕ) (xs : List ι) :=
  collect (interval q) fun c =>
    lift X (pair q h d c) c (q^3) (columns X q h d c (part xs (middle X q h) c))

def pointwise (X : Instance ι) (q : ℕ) (h : ℚ) (xs : List ι) :=
  collect (ends q) fun d =>
    lift X (last q h d) d (q^3) (row X q h d (part xs (outer X q h) d))

theorem columns_spec (hq : 2 ≤ q) (hh : 0 < h) (hn : xs.Nodup)
    (hx : ∀ i ∈ xs, X.height i ≤ h)
    (hkey : ∀ i ∈ xs, outer X q h i = d ∧ middle X q h i = c) :
    Bound X (pair q h d c) xs (columns X q h d c xs) (rate (q^3))
      (∑ m ∈ byPair q d c, fee q h m) := by
  rw [← indices_set]
  apply collect_bound (tag := digit X q h) (indices_nodup _ _ _)
  · intro i hi
    exact mem_indices.mpr ⟨index_mem hq (X.pos i) (hx i hi),hkey i hi⟩
  intro m hm
  obtain ⟨hm',hd,hc⟩ := mem_indices.mp hm
  obtain ⟨ha,ha',_⟩ := key_bounds hq hm'
  have hu : 0 < entry q h m := div_pos (height_pos hq hh) (by exact_mod_cast den_pos hq hm')
  have hp := priced_column (X := X) (h := h) (cube hq) hu ha ha'
    (hn.filter (fun i => decide (digit X q h i = m))) (by
      intro i hi
      obtain ⟨hi',he⟩ := List.mem_filter.mp hi
      have hdig : index q h (X.height i) = m := of_decide_eq_true he
      rw [← hdig]
      exact round_bound hq (X.pos i) (hx i hi'))
  rw [first_height hq hm' h,hd,hc] at hp
  unfold fee
  rw [hd,hc]
  exact hp

theorem row_spec (hq : 2 ≤ q) (hh : 0 < h) (hd : d ∈ ends q) (hn : xs.Nodup)
    (hx : ∀ i ∈ xs, X.height i ≤ h) (hkey : ∀ i ∈ xs, outer X q h i = d) :
    Bound X (last q h d) xs (row X q h d xs) (factor (q^3) * rate (q^3))
      (middleFee q h d) := by
  let err := fun c => factor (q^3) * (∑ m ∈ byPair q d c, fee q h m) + price (q^3)*last q h d
  have he : middleFee q h d = ∑ c ∈ (interval q).toFinset, err c := by
    have hmap (m : ℕ) (hm : m ∈ byEnd q d) : midKey q m ∈ factors q :=
      (key_bounds hq (mem_filter.mp hm).1).2.2.1
    unfold middleFee err byPair
    rw [interval_set,sum_add_distrib,← mul_sum,← mul_sum,sum_fiberwise_of_maps_to hmap]
  rw [he]
  apply collect_bound (tag := middle X q h) (interval_nodup _)
  · intro i hi
    exact Small.mem_interval.mpr
      (key_bounds hq (index_mem hq (X.pos i) (hx i hi))).2.2.1
  intro c hc
  have hn' : (part xs (middle X q h) c).Nodup := hn.filter _
  have hp := columns_spec (X := X) (d := d) (c := c) hq hh hn'
    (fun i hi => hx i (List.mem_filter.mp hi).1)
    (fun i hi => ⟨hkey i (List.mem_filter.mp hi).1,of_decide_eq_true (List.mem_filter.mp hi).2⟩)
  obtain ⟨hc₁,hc₂⟩ := mid_bounds hq hc
  have ht := hp.step (cube hq) (pair_pos hq hh hd hc) hc₁ hc₂ hn'
  rw [pair_eq hq hc d h] at ht
  exact ht

theorem pointwise_spec (hq : 2 ≤ q) (hh : 0 < h) (hn : xs.Nodup)
    (hx : ∀ i ∈ xs, X.height i ≤ h) :
    Bound X (height q h) xs (pointwise X q h xs) (overall (q^3)) (finalFee q h) := by
  let err := fun d => factor (q^3)*middleFee q h d + price (q^3)*height q h
  have he : finalFee q h = ∑ d ∈ (ends q).toFinset, err d := by
    unfold finalFee err
    rw [ends_set,sum_add_distrib,← mul_sum,← mul_sum]
  rw [he]
  apply collect_bound (tag := outer X q h) (ends_nodup hq)
  · intro i hi
    exact (key_bounds hq (index_mem hq (X.pos i) (hx i hi))).2.2.2
  intro d hd
  have hn' : (part xs (outer X q h) d).Nodup := hn.filter _
  have hp := row_spec (X := X) hq hh hd hn'
    (fun i hi => hx i (List.mem_filter.mp hi).1)
    (fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2)
  obtain ⟨hd₁,hd₂⟩ := end_bounds hq hd
  have ht := hp.step (cube hq) (last_pos hq hh hd) hd₁ hd₂ hn'
  rw [last_eq hq hd h] at ht
  exact ht

end DSA.Box.Fine
