/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMRestoreBounds

@[expose] public section

namespace DSA.RAM.Peak.Restore
open Exact Exact.Term Block Machine.SweepTape
open scoped DSA.RAM.Block

open DSA.Reduction

variable {n d B U : ℕ} {X : Instance (Fin n)} {A : Projection n}
    {y : Fin A.m → ℕ} {C : ℝ} {ε : ℚ}

theorem bit_count {I : Words} (h : Valid B I) :
    inputLength (encodeInput I) ≤ I.size * Exact.span B := by
  have hh (xs : List ℤ) (hs : ∀ i ∈ xs, bits i ≤ Exact.span B) :
      (xs.map bits).sum ≤ xs.length * Exact.span B := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,add_mul,one_mul,add_comm]
      exact Nat.add_le_add (ih (fun _ hx => hs _ (List.mem_cons_of_mem _ hx))) (hs _ (by simp))
  have hl : (encodeInput I).toList.length = I.size := by simp [encodeInput]
  apply (hh (encodeInput I).toList ?_).trans_eq (congrArg (· * Exact.span B) hl)
  intro x hx
  obtain ⟨i,hi,hx'⟩ := List.getElem_of_mem hx
  have hi' : i < I.size := by rw [← hl];exact hi
  rw [← hx']
  simp only [encodeInput,Array.getElem_toList,Array.getElem_map,Int.ofNat_eq_natCast]
  exact Exact.short (by simpa [load,hi'] using h i)

def reduced (A : Projection n) (d : ℕ) (hd : 0 < d) := (grid (degree d) (large hd)).rounded A.Z

def work (n d U : ℕ) := constant * (n+1) * (width n (degree d) U)^3

variable [Nonempty (Fin n)]

abbrev Encoding (X : Instance (Fin n)) (d : ℕ) (A : Projection n) :=
  OffsetCode (multiplier X d) (degree d) A

def Answer (X : Instance (Fin n)) (ε : ℚ) (d : ℕ) (A : Projection n)
    (y : Fin A.m → ℕ) (c : Encoding X d A) (U : ℕ) :=
  let t := work n d U
  let I := input c y
  let u := runFor decoder.program I t
  let b := bottoms (multiplier X d) (degree d) A y
  inputLength I ≤ (5+4*n) * width n (degree d) U ∧ u.status = .halted ∧ u.time ≤ t ∧
    (∀ i ≤ t, footprint (runFor decoder.program I i) ≤ t) ∧ result u = output b ∧
    (∀ i, b i ≤ 64*n^2*d) ∧ ∃ H, X.Approx (1+ε) (fun i => (Near.step X d:ℝ)*b i) H

theorem solve (he : 0 < ε) (h1 : ε ≤ 1) (hd : 1/ε ≤ d)
    (h : PacketSpec (normalized X d) (Near.quarter d) A)
    (hy : (reduced A d (by exact_mod_cast (one_div_pos.mpr he).trans_le hd)).Optimal
      (fun i => (y i:ℝ)) C)
    (c : Encoding X d A) (hc : c.Fits U) : Answer X ε d A y c U := by
  have hd' : 0 < d := by exact_mod_cast (one_div_pos.mpr he).trans_le hd
  have hh := dyadic he h1 hd h hy
  have hr := c.correct (large hd') y (fun i => (h.expansion.range i).1)
  have hk := peak_bound (X := A.Z) (large hd') h.minimum h.peak
  have hz := solution_bound ((grid (degree d) (large hd')).integral A.Z) hk hy
  let D := degree d
  let M := radius n D
  let B := budget n D U
  have b : Bounds n d M := bounds n hd'
  have hv : Room c y B := by
    have hu : U ≤ B := le_max_left _ _
    have hb : M ≤ B := b.within
    have h₄ : M^4 ≤ B := b.extend (by decide)
    have h₆ : M^6 ≤ B := b.extend (by decide)
    refine ⟨b.jobs.trans hb,h.count.trans (b.jobs.trans hb),
      (multiplier_bound X hd').trans (b.heights.trans h₄),b.degree.trans hb,
      b.reciprocal.trans hb,b.power.trans hb,large hd',?_,?_,?_⟩
    · exact fun i => ⟨(hc i).1.trans hu,(hc i).2.trans hu⟩
    · intro i
      apply (hz i).trans ((Nat.pow_le_pow_left b.integer 2).trans _)
      rw [← pow_mul]
      exact h₆
    intro i
    rw [hr]
    exact (hh.1 i).trans (b.heights.trans h₄)
  have hw : Exact.span B ≤ width n D U := width_bound _ _ _
  have ht : time n B ≤ work n d U := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _)
  obtain ⟨hs,ht',ho,hp⟩ := uniform hv ht
  refine ⟨?_,hs,ht',hp,by rw [ho,hr],hh⟩
  apply (bit_count hv.valid).trans
  rw [length]
  exact Nat.mul_le_mul (by have := h.count;omega) hw

def shortCode (X : Instance (Fin n)) (A : Projection n) (hd : 0 < d) :=
  short (multiplier_pos X d) (large hd) A

theorem short_fits (h : PacketSpec (normalized X d) (Near.quarter d) A)
    (hq : 0 < Near.quarter d) (hd : 0 < d) :
    (shortCode X A hd).Fits (radius n (degree d)^8) := by
  intro i
  have hu := (bounds n hd).short_le X hd
  have hv := short_bound (multiplier_pos X d) (large hd) (offset_bound hq h) i
  exact ⟨hv.1.trans hu,hv.2.trans hu⟩

end DSA.RAM.Peak.Restore
