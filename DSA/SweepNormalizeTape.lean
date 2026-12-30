/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepMenuCost
public import DSA.BoxMachine

@[expose] public section

/-!
# Computing normalized and rounded requests for one guess

Grid sizes are binary. Only the degree and the number of rounding levels
need unary encodings. The backward scan tests the same thresholds as the
recurrence defining the rounding index.
-/
namespace DSA.Machine.SweepTape

open DSA.Parameters DSA.Parameters.Trial
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def precisionAt (pad D : ℕ) :=
  10^5*(base D)^2*count (base D) (D+1)*(grids pad D 0).length

def tauAt (pad D : ℕ) : ℚ := 1 / precisionAt pad D
def tinyAt (pad D : ℕ) : ℚ := 1 / ((precisionAt pad D)^40 : ℕ)

theorem precisionAt_eq {pad D : ℕ} (h : EnoughSpace D pad) :
    precisionAt pad D = precision D (base D) := by
  have hh : (grids pad D 0).length = destinations D (base D) := by
    rw [grids_eq h,List.length_map,Menu.size _ (Menu.cells_nodup D) Menu.mem_cells,
      Address.shared_count]
  rw [precisionAt,hh]
  rfl

theorem tauAt_eq {pad D : ℕ} (h : EnoughSpace D pad) : tauAt pad D = tau D := by
  rw [tauAt,precisionAt_eq h]
  rfl

theorem tinyAt_eq {pad D : ℕ} (h : EnoughSpace D pad) : tinyAt pad D = tiny D := by
  rw [tinyAt,precisionAt_eq h]
  rfl

def scan (l r x : ℚ) (n : ℕ) :=
  (((List.range n).reverse.filter fun i => decide (l*r^i < x)).map Nat.succ).headD 0

theorem scan_eq (l r x : ℚ) (n : ℕ) : scan l r x n = Rounding.index l r x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan,Rounding.index,List.range_succ,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.filter_cons]
    by_cases h : x ≤ l * r ^ n
    · simpa only [scan,h,ite_true,not_lt.mpr h,decide_false,Bool.false_eq_true,ite_false] using ih
    · simp [lt_of_not_ge h,h]

def roundAt (pad D : ℕ) (x : ℚ) :=
  if x ≤ tinyAt pad D then x else
    tinyAt pad D * Rounding.ratio D ^ Rounding.index (tinyAt pad D) (Rounding.ratio D) x (classes D)

def normalize (pad D : ℕ) (H : ℚ) (xs : List Row) : List Row :=
  xs.map fun r => (r.1,r.2.1,roundAt pad D (r.2.2 / scale D H))

theorem normalize_eq {pad n D : ℕ} {H : ℚ} {X : Instance (Fin n)} (h : EnoughSpace D pad)
    (T : Parameters.Trial X D H) : normalize pad D H (rows X) = rows T.rounded := by
  simp only [normalize,rows,List.map_ofFn,roundAt,tinyAt_eq h]
  rfl

variable {α : Type} {E : α ↪ Tape} {D p n : α → ℕ} {H l r x : α → ℚ}

theorem precisionAt_time (hp : ComputableInPolyTime p E encUnary)
    (hd : ComputableInPolyTime D E encUnary) :
    ComputableInPolyTime (fun u => precisionAt (p u) (D u)) E encNat :=
  binary_mul' (binary_mul' (binary_mul' (const (10^5)) (binary_pow' (base_time hd) (const 2)))
    (count_time hd (unary_add' hd (const 1)))) (unary_to_binary.comp
      ((length_list faceCode).comp (grids_time hp hd (const 0))))

theorem tauAt_time (hp : ComputableInPolyTime p E encUnary)
    (hd : ComputableInPolyTime D E encUnary) :
    ComputableInPolyTime (fun u => tauAt (p u) (D u)) E encRat :=
  rat_div' (const 1) (rat_natCast.comp (precisionAt_time hp hd))

theorem tinyAt_time (hp : ComputableInPolyTime p E encUnary)
    (hd : ComputableInPolyTime D E encUnary) :
    ComputableInPolyTime (fun u => tinyAt (p u) (D u)) E encRat :=
  rat_div' (const 1) (rat_natCast.comp (binary_pow' (precisionAt_time hp hd) (const 40)))

theorem ratio_time (hd : ComputableInPolyTime D E encUnary) :
    ComputableInPolyTime (fun u => Rounding.ratio (D u)) E encRat :=
  rat_add' (const 1) (rat_div' (const 1) (rat_natCast.comp (unary_to_binary.comp hd)))

theorem scale_time (hd : ComputableInPolyTime D E encUnary)
    (hH : ComputableInPolyTime H E encRat) :
    ComputableInPolyTime (fun u => scale (D u) (H u)) E encRat :=
  rat_mul' (rat_mul' (rat_add' (const 1) (rat_mul' (const 4) (error_time hd))) (ratio_time hd)) hH

theorem classes_time (hd : ComputableInPolyTime D E encUnary) :
    ComputableInPolyTime (fun u => classes (D u)) E encUnary :=
  unary_mul' hd (unary_mul' (unary_mul' (const 160000) hd)
    (unary_add' (Boxing.log_time.comp (unary_to_binary.comp hd)) (const 1)))

theorem index_time (hl : ComputableInPolyTime l E encRat) (hr : ComputableInPolyTime r E encRat)
    (hx : ComputableInPolyTime x E encRat) (hn : ComputableInPolyTime n E encUnary) :
    ComputableInPolyTime (fun u => Rounding.index (l u) (r u) (x u) (n u)) E encUnary := by
  simp only [← scan_eq,scan]
  apply (headD (encA := encUnary) (encL := encList encUnary) 0).comp
  apply (ComputableInPolyTime.map unary_succ).comp
  apply filterWithInput ((listReverse encUnary).comp (range.comp hn))
  exact rat_lt' (rat_mul' (hl.comp (fst _ _)) (rat_pow' (hr.comp (fst _ _))
    (snd _ _))) (hx.comp (fst _ _))

theorem roundAt_time (hp : ComputableInPolyTime p E encUnary)
    (hd : ComputableInPolyTime D E encUnary) (hx : ComputableInPolyTime x E encRat) :
    ComputableInPolyTime (fun u => roundAt (p u) (D u) (x u)) E encRat := by
  have ht := tinyAt_time hp hd
  have hr := ratio_time hd
  exact ite_decide (rat_le' hx ht) hx (rat_mul' ht
    (rat_pow' hr (index_time ht hr hx (classes_time hd))))

theorem normalize_time {xs : α → List Row} (hp : ComputableInPolyTime p E encUnary)
    (hd : ComputableInPolyTime D E encUnary) (hH : ComputableInPolyTime H E encRat)
    (hs : ComputableInPolyTime xs E (encList rowCode)) :
    ComputableInPolyTime (fun u => normalize (p u) (D u) (H u) (xs u)) E (encList rowCode) := by
  unfold normalize rowCode
  apply mapWithInput hs
  exact (snd _ _).fst'.prod ((snd _ _).snd'.fst'.prod
    (roundAt_time (hp.comp (fst _ _)) (hd.comp (fst _ _))
      (rat_div' (snd _ _).snd'.snd' ((scale_time hd hH).comp (fst _ _)))))

end DSA.Machine.SweepTape
