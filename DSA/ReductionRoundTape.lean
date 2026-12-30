/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReductionRoundSize
public import DSA.SweepNormalizeTape

/-!
# Computing the reduction parameters without a list of cells

The unary parameter is the original accuracy d. The binary rational
accuracy also occurs in the data. A bounded conversion computes the
internal precision with no assumption about malformed data. The sum
defining the destination count has only D+2 terms, each in binary.
-/

@[expose] public section

namespace DSA.Reduction

open Parameters Machine
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def degree (d : ℕ) (ε : ℚ) := 1024 * min (8*d) (Rounding.accuracy (ε/8))

theorem degree_eq (ε : ℚ) : degree (Rounding.accuracy ε) ε = Sweep.D (ε/8) := by
  rw [degree,min_eq_right (accuracy_eighth _)]
  rfl

theorem destinations_sum (D : ℕ) :
    destinations D (base D) = 1 + ((List.range (D+2)).map (count (base D))).sum := by
  rw [← List.sum_toFinset _ (List.nodup_range),List.toFinset_range]
  rfl

variable {α : Type} {E : α ↪ Tape} {d D : α → ℕ} {ε x : α → ℚ}

theorem degree_time (hd : ComputableInPolyTime d E encUnary)
    (hε : ComputableInPolyTime ε E encRat) :
    ComputableInPolyTime (fun u => degree (d u) (ε u)) E encUnary :=
  unary_mul' (const 1024) (binary_min_unary' (unary_mul' (const 8) hd)
    (Machine.accuracy_time.comp (rat_div' hε (const 8))))

theorem destinations_time (hd : ComputableInPolyTime D E encUnary) :
    ComputableInPolyTime (fun u => destinations (D u) (base (D u))) E encNat := by
  simp only [destinations_sum]
  apply binary_add' (const 1)
  apply binary_sum.comp
  apply mapWithInput (range.comp (unary_add' hd (const 2)))
  exact SweepTape.count_time (hd.comp (fst _ _)) (snd _ _)

theorem precision_time (hd : ComputableInPolyTime D E encUnary) :
    ComputableInPolyTime (fun u => precision (D u) (base (D u))) E encNat :=
  binary_mul' (binary_mul' (binary_mul' (const (10^5))
    (binary_pow' (SweepTape.base_time hd) (const 2)))
      (SweepTape.count_time hd (unary_add' hd (const 1)))) (destinations_time hd)

theorem tau_time (hd : ComputableInPolyTime D E encUnary) :
    ComputableInPolyTime (fun u => tau (D u)) E encRat :=
  rat_div' (const 1) (rat_natCast.comp (precision_time hd))

theorem tinyDen_time (hd : ComputableInPolyTime D E encUnary) :
    ComputableInPolyTime (fun u => tinyDen (D u) (base (D u))) E encNat :=
  binary_pow' (precision_time hd) (const 40)

theorem tiny_time (hd : ComputableInPolyTime D E encUnary) :
    ComputableInPolyTime (fun u => tiny (D u)) E encRat :=
  rat_div' (const 1) (rat_natCast.comp (tinyDen_time hd))

theorem unit_time (hd : ComputableInPolyTime D E encUnary) :
    ComputableInPolyTime (fun u => tiny (D u) / (D u : ℚ)) E encRat :=
  rat_div' (tiny_time hd) (rat_natCast.comp (unary_to_binary.comp hd))

theorem integerBound_time (hd : ComputableInPolyTime D E encUnary) :
    ComputableInPolyTime (fun u => integerBound (D u)) E encNat :=
  binary_mul' (binary_mul' (const 2) (unary_to_binary.comp hd)) (tinyDen_time hd)

def integerHeight (D : ℕ) (x : ℚ) :=
  let j := Rounding.index (tiny D) (Rounding.ratio D) x (classes D)
  ⌈(tiny D * Rounding.ratio D ^ j) / (tiny D / D)⌉₊

theorem integerHeight_time (hd : ComputableInPolyTime D E encUnary)
    (hx : ComputableInPolyTime x E encRat) :
    ComputableInPolyTime (fun u => integerHeight (D u) (x u)) E encNat := by
  have ht := tiny_time hd
  have hr := SweepTape.ratio_time hd
  have hi := SweepTape.index_time ht hr hx (SweepTape.classes_time hd)
  exact Boxing.ceil_time.comp (rat_div' (rat_mul' ht (rat_pow' hr hi)) (unit_time hd))

theorem integerHeight_eq {D : ℕ} (hd : 1024 ≤ D) (x : ℚ) :
    integerHeight D x = (grid D hd).round x := rfl

end DSA.Reduction
