/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveImposed
public import DSA.ReserveIntervals

/-!
# Cost of the ends of long gaps

At most one simultaneous envelope can extend beyond either end of a
given cell while meeting the cell. All other envelopes meeting the cell
fit inside it. Counting both end cells of every long gap gives the
required width bound, even if the two cells coincide.
-/

@[expose] public section

namespace DSA.Reserve.Demand

open Finset

variable {A I K : Type*} [LinearOrder A] [Fintype A]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

structure Envelopes (w : A → K) (c : K) (I : Type*) where
  jobs : Finset I
  env : I → Finset A
  height : I → K
  convex : ∀ i ∈ jobs, interval (env i)
  disjoint : Set.PairwiseDisjoint (↑jobs) env
  nonneg : ∀ i ∈ jobs, 0 ≤ height i
  fit : ∀ i ∈ jobs, height i ≤ width w (env i)
  small : ∀ i ∈ jobs, height i ≤ 2*c

variable {w : A → K} {c : K}

namespace Envelopes

variable (E : Envelopes w c I)

omit [Fintype A] in
theorem one (hc : 0 ≤ c) (x : A) :
    (∑ i ∈ E.jobs, if x ∈ E.env i then E.height i else 0) ≤ 2*c := by
  let t := E.jobs.filter fun i => x ∈ E.env i
  have ht : t.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi',hx⟩ := mem_filter.mp hi
    obtain ⟨hj',hx'⟩ := mem_filter.mp hj
    by_contra hn
    exact disjoint_left.mp (E.disjoint hi' hj' hn) hx hx'
  rw [← sum_filter]
  apply (sum_le_sum (s := t) (fun i hi => E.small i (mem_filter.mp hi).1)).trans
  rw [sum_const,nsmul_eq_mul]
  have h₁ : (t.card : K) ≤ 1 := by exact_mod_cast ht
  exact mul_le_of_le_one_left (by positivity) h₁

omit [Fintype A] in
theorem inside (hw : ∀ x, 0 ≤ w x) (s : Finset A) :
    (∑ i ∈ E.jobs, if E.env i ⊆ s then E.height i else 0) ≤ width w s := by
  let t := E.jobs.filter fun i => E.env i ⊆ s
  have sub : t.biUnion E.env ⊆ s := by
    intro x hx
    obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hi).2 hx'
  have dis : Set.PairwiseDisjoint (↑t) E.env :=
    fun _ hi _ hj hne => E.disjoint (mem_filter.mp hi).1 (mem_filter.mp hj).1 hne
  rw [← sum_filter]
  apply (sum_le_sum (s := t) (fun i hi => E.fit i (mem_filter.mp hi).1)).trans
  unfold width
  rw [← sum_biUnion dis]
  exact width_mono hw sub

def contact (s : Finset A) (i : I) := ∃ x ∈ E.env i, x ∈ s

instance (s : Finset A) (i : I) : Decidable (E.contact s i) := by
  unfold contact
  infer_instance

omit [Fintype A] in
theorem interval_loss (hw : ∀ x, 0 ≤ w x) (hc : 0 ≤ c)
    {s : Finset A} (hn : s.Nonempty) (hs : interval s) :
    (∑ i ∈ E.jobs, if E.contact s i then E.height i else 0) ≤ width w s + 4*c := by
  have per (i : I) (hi : i ∈ E.jobs) :
      (if E.contact s i then E.height i else 0) ≤
        (if E.env i ⊆ s then E.height i else 0) +
        (if s.min' hn ∈ E.env i then E.height i else 0) +
        (if s.max' hn ∈ E.env i then E.height i else 0) := by
    have hh := E.nonneg i hi
    by_cases h : E.contact s i
    · rw [ite_eq_left h]
      obtain ⟨y,hy,hy'⟩ := h
      by_cases hsub : E.env i ⊆ s
      · rw [ite_eq_left hsub]
        split_ifs <;> linarith
      obtain ⟨x,hx,hx'⟩ := not_subset.mp hsub
      rcases Row.end_mem hn hs (E.convex i hi) hx hx' hy hy' with h | h <;>
        rw [ite_eq_left h] <;> split_ifs <;> linarith
    · rw [ite_eq_right h]
      split_ifs <;> linarith
  apply (sum_le_sum per).trans
  rw [sum_add_distrib,sum_add_distrib]
  linarith [E.inside hw s, E.one hc (s.min' hn), E.one hc (s.max' hn)]

variable (R : Row A) (j : ℕ)

def cell (x : A) := univ.filter fun y => R.cell j x = R.cell j y

theorem cell_loss (hw : ∀ x, 0 ≤ w x) (hc : 0 ≤ c)
    (x : A) (hcell : width w (cell R j x) ≤ c) :
    (∑ i ∈ E.jobs, if E.contact (cell R j x) i then E.height i else 0) ≤ 5*c := by
  have hn : (cell R j x).Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hs : interval (cell R j x) := by
    intro a b d ha hd hab hbd
    have ea := (mem_filter.mp ha).2
    have ed := (mem_filter.mp hd).2
    exact mem_filter.mpr ⟨mem_univ _,ea.trans (R.convex j hab hbd (ea.symm.trans ed))⟩
  linarith [E.interval_loss hw hc hn hs]

noncomputable def hit (t : Finset A) (i : I) : K := by
  classical
  exact if R.touches j (E.env i) t then E.height i else 0

theorem ends (hw : ∀ x, 0 ≤ w x) (hc : 0 ≤ c)
    (hcell : ∀ x, width w (cell R j x) ≤ c) {t : Finset A} (hn : t.Nonempty) :
    (∑ i ∈ E.jobs, E.hit R j t i) ≤ 10*c := by
  classical
  have per (i : I) (hi : i ∈ E.jobs) :
      E.hit R j t i ≤
        (if E.contact (cell R j (t.min' hn)) i then E.height i else 0) +
        (if E.contact (cell R j (t.max' hn)) i then E.height i else 0) := by
    have hh := E.nonneg i hi
    unfold hit
    split
    · rename_i h
      obtain ⟨_,x,hx,h|h⟩ := h
      · have hy : E.contact (cell R j (t.min' hn)) i :=
          ⟨x,hx,mem_filter.mpr ⟨mem_univ _,h⟩⟩
        rw [ite_eq_left hy]
        split <;> linarith
      · have hy : E.contact (cell R j (t.max' hn)) i :=
          ⟨x,hx,mem_filter.mpr ⟨mem_univ _,h⟩⟩
        rw [ite_eq_left hy]
        split <;> linarith
    · split_ifs <;> linarith
  apply (sum_le_sum per).trans
  rw [sum_add_distrib]
  linarith [E.cell_loss R j hw hc _ (hcell (t.min' hn)),
    E.cell_loss R j hw hc _ (hcell (t.max' hn))]

/-- At one level and one previous stop, count all candidates whose
envelopes touch end cells of long gaps. A candidate may be counted twice. -/
theorem long_loss (hw : ∀ x, 0 ≤ w x) (h₁ : ∑ x, w x ≤ 1) (hc : 0 ≤ c)
    (hcell : ∀ x, width w (cell R j x) ≤ c) (gaps : Finset (Finset A))
    (hg : ∀ s ∈ gaps, R.Gap (j+1) s)
    {v : K} (hv : 0 < v) (hlong : ∀ s ∈ gaps, v ≤ width w s) :
    (∑ t ∈ gaps, ∑ i ∈ E.jobs, E.hit R j t i) ≤ 12*c/v := by
  have dis : Set.PairwiseDisjoint (↑gaps : Set (Finset A)) id := by
    intro s hs t ht hne
    exact disjoint_left.mpr fun _ hx hy => hne ((hg _ hs).equal (hg _ ht) hx hy)
  have size : (gaps.card : K) * v ≤ 1 := by
    have h := sum_le_sum hlong
    rw [sum_const,nsmul_eq_mul] at h
    apply h.trans
    have ht := (width_mono hw (subset_univ (gaps.biUnion id))).trans h₁
    unfold width at *
    rw [sum_biUnion dis] at ht
    exact ht
  apply (sum_le_sum (s := gaps) (fun t ht =>
    E.ends R j hw hc hcell (hg t ht).nonempty)).trans
  rw [sum_const,nsmul_eq_mul,le_div_iff₀ hv]
  linarith [mul_le_mul_of_nonneg_right size hc]

/-- Combine the local classification over all earlier stops, including
the current stop. The excluded region contains the envelopes meeting
unstable cells or lying near a parent boundary. -/
theorem classified_loss {P : Type*} [Fintype P]
    (hw : ∀ x, 0 ≤ w x) (h₁ : ∑ x, w x ≤ 1) (hc : 0 ≤ c)
    (rows : P → Row A) (gaps : P → Finset (Finset A)) (excluded : Finset A)
    (hcell : ∀ p x, width w (cell (rows p) j x) ≤ c)
    (hg : ∀ p s, s ∈ gaps p → (rows p).Gap (j+1) s)
    {v : K} (hv : 0 < v) (hlong : ∀ p s, s ∈ gaps p → v ≤ width w s)
    (hclass : ∀ i ∈ E.jobs, E.env i ⊆ excluded ∨
      ∃ p t, t ∈ gaps p ∧ (rows p).touches j (E.env i) t) :
    (∑ i ∈ E.jobs, E.height i) ≤ width w excluded + (Fintype.card P : K) * (12*c/v) := by
  classical
  have per (i : I) (hi : i ∈ E.jobs) : E.height i ≤
      (if E.env i ⊆ excluded then E.height i else 0) +
      ∑ p, ∑ t ∈ gaps p, E.hit (rows p) j t i := by
    have hh := E.nonneg i hi
    have hn (p : P) (t : Finset A) : 0 ≤ E.hit (rows p) j t i := by
      unfold hit
      split <;> first | exact hh | exact le_rfl
    have hn' (p : P) : 0 ≤ ∑ t ∈ gaps p, E.hit (rows p) j t i :=
      sum_nonneg fun t _ => hn p t
    rcases hclass i hi with h | ⟨p,t,ht,h⟩
    · rw [ite_eq_left h]
      exact le_add_of_nonneg_right (sum_nonneg fun p _ => hn' p)
    · apply le_trans _ (le_add_of_nonneg_left (by split <;> first | exact hh | exact le_rfl))
      apply le_trans _ (single_le_sum (f := fun p => ∑ t ∈ gaps p, E.hit (rows p) j t i)
        (fun p _ => hn' p) (mem_univ p))
      apply le_trans _ (single_le_sum (f := fun t => E.hit (rows p) j t i)
        (fun t _ => hn p t) ht)
      rw [hit,ite_eq_left h]
  apply (sum_le_sum per).trans
  rw [sum_add_distrib, sum_comm (f := fun i p => ∑ t ∈ gaps p, E.hit (rows p) j t i)]
  apply add_le_add (E.inside hw excluded)
  have bound (p : P) : (∑ i ∈ E.jobs, ∑ t ∈ gaps p, E.hit (rows p) j t i) ≤ 12*c/v := by
    rw [sum_comm]
    exact E.long_loss (rows p) j hw h₁ hc (hcell p) _ (hg p) hv (hlong p)
  apply (sum_le_sum (s := univ) (fun p _ => bound p)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]

end Envelopes

theorem imposed_arithmetic {p D S : K} (hS : 8 ≤ S)
    (hp : 0 ≤ p) (hp' : p ≤ S) (hd : 0 ≤ D) (hd' : D ≤ S) :
    p * D * ((1+80*S^56) * (1/S^120) + 24/S^42 + 12/S^6) ≤ (1/S)^2 := by
  have hs : 0 < S := by linarith
  have h₁ : 1 ≤ S := by linarith
  have h₂ : (1+80*S^56) ≤ S^114 := by
    have hu : 1 ≤ S^56 := one_le_pow₀ h₁
    have ha : 81 ≤ S^58 := by
      apply le_trans _ (pow_le_pow_right₀ h₁ (by decide : 3 ≤ 58))
      exact (by norm_num : (81 : K) ≤ 8^3).trans (pow_le_pow_left₀ (by norm_num) hS _)
    rw [show 114 = 58+56 by decide,pow_add]
    apply le_trans _ (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ S^56))
    linarith
  have hx : (1+80*S^56) * (1/S^120) ≤ 1/S^6 := by
    rw [← mul_div_assoc,mul_one]
    exact inverse_compare hs 114 6 h₂
  have hy : 24 / S^42 ≤ 1/S^6 := by
    apply inverse_compare hs 36 6
    apply le_trans _ (pow_le_pow_right₀ h₁ (by decide : 2 ≤ 36))
    nlinarith
  have hz : p * D * 14 ≤ S^4 := by
    rw [show 4 = 2+2 by decide,pow_add]
    have hpd : p*D ≤ S^2 := by rw [sq]; exact mul_le_mul hp' hd' hd hs.le
    exact mul_le_mul hpd (by nlinarith) (by norm_num) (by positivity)
  have hc : (1+80*S^56) * (1/S^120) + 24/S^42 + 12/S^6 ≤ 14/S^6 := by
    have h : 1/S^6 + 1/S^6 + 12/S^6 = 14/S^6 := by ring
    exact (add_le_add (add_le_add hx hy) le_rfl).trans_eq h
  apply (mul_le_mul_of_nonneg_left hc (mul_nonneg hp hd)).trans
  rw [← mul_div_assoc, div_pow, one_pow]
  exact inverse_compare hs 4 2 hz

end DSA.Reserve.Demand
