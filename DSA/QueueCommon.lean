/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueCoverTape
public import DSA.QueueCatalog

@[expose] public section

/-!
# The ordered cover with a binary rational error budget

The chain algorithm works even when the requests have no slot in common.
Each label distinguishes one input record, including at tied endpoints.
Ordering a key class by the two enlarged endpoints gives a queue when
the heights are equal. Both endpoints are copied from original requests.
-/
namespace DSA.Queue
open Machine Machine.Boxing Layer
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {xs ys : Chain} {Q : ℕ} {es : List Link} {e : Link} {δ : ℚ}

theorem Layer.origin_stop (h : Cover xs Q es ys) (he : e ∈ es) :
    ∃ i ∈ xs, stop i = stop (enlarged es e) := by
  rcases max_mem ((es.filter (earlier es e)).map fun j => stop (target j))
      (stop (target e)) with h₀ | h₁
  · exact ⟨_,h.target_mem he,h₀.symm⟩
  obtain ⟨j,hj,hj'⟩ := List.mem_map.mp h₁
  exact ⟨_,h.target_mem (List.mem_filter.mp hj).1,hj'⟩

def solveWithError (p : Chain × ℚ) := solve (p.1,⌈1/p.2⌉₊)

theorem solveWithError_time : ComputableInPolyTime solveWithError (encProd chainCode encRat)
    (encProd (encList coverRecordCode) chainCode) :=
  solve_time.comp ((fst chainCode encRat).prod (ceil_time.comp (rat_div' (const 1) (snd _ _))))

theorem Cover.count (h : Cover xs Q es ys) :
    (es.map Prod.fst).toFinset.card ≤ (xs.length.log2+1)*(2*Q) := by
  have hh : (es.map Prod.fst).toFinset ⊆
      (Finset.range (xs.length.log2+1)) ×ˢ (Finset.range (2*Q)) := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (h.keys _ hi).1),
      Finset.mem_range.mpr (h.keys _ hi).2⟩
  simpa only [Finset.card_product,Finset.card_range] using Finset.card_le_card hh

theorem error_count (hd : 0 < δ) (hd' : δ < 1) (n : ℕ) :
    (((n.log2+1)*(2*⌈1/δ⌉₊):ℕ):ℚ) ≤ 6*((Nat.clog 2 (2*n) : ℚ)+1)^3/δ := by
  have he : n.log2 ≤ Nat.clog 2 (2*n) := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_mono_right (show n ≤ 2*n by omega)).trans (Nat.log_le_clog _ _)
  have ht : (n.log2:ℚ)+1 ≤ ((Nat.clog 2 (2*n):ℚ)+1)^3 := by
    exact_mod_cast (Nat.succ_le_succ he).trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  have hq : (⌈1/δ⌉₊:ℚ) * δ ≤ 2 := by
    have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/δ)
    have hu := mul_lt_mul_of_pos_right hh hd
    rw [add_mul,div_mul_cancel₀ _ hd.ne'] at hu
    linarith
  apply (le_div_iff₀ hd).mpr
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (n.log2:ℚ)+1)]

theorem common_slot (hx : xs.Nodup) (hs : Same xs) (hd : 0 < δ) (hd' : δ < 1) :
    ∃ (es : List Link) (om : Chain), solveWithError (xs,δ) = (records es,om) ∧
      Cover xs ⌈1/δ⌉₊ es om ∧
      (om.length:ℚ) ≤ δ*xs.length ∧
      ((es.map Prod.fst).toFinset.card:ℚ) ≤ 6*((Nat.clog 2 (2*xs.length):ℚ)+1)^3/δ ∧
      ∀ e ∈ es, (enlarged es e).1.2.2 = (source e).1.2.2 ∧
        (∃ i ∈ xs, start i = start (enlarged es e)) ∧
        (∃ j ∈ xs, stop j = stop (enlarged es e)) := by
  obtain ⟨es,om,he,h⟩ := solve_cover hx (Nat.ceil_pos.mpr (one_div_pos.mpr hd))
  refine ⟨es,om,he,h,?_,(Nat.cast_le.mpr h.count).trans (error_count hd hd' _),
    fun _ hi => ⟨h.height hs hi,origin_start h hi,origin_stop h hi⟩⟩
  have ha := mul_le_mul_of_nonneg_right (Nat.le_ceil (1/δ)) (Nat.cast_nonneg (α:=ℚ) om.length)
  have hu := ha.trans (show (⌈1/δ⌉₊:ℚ)*om.length ≤ xs.length by exact_mod_cast h.loss)
  rw [div_mul_eq_mul_div,one_mul] at hu
  rw [mul_comm δ]
  exact (div_le_iff₀ hd).mp hu

end DSA.Queue
