/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxChoice
public import DSA.BoxSharpMachine

@[expose] public section

/-!
# Choosing the packing order from the input requests

The peak and the largest height determine the dyadic order. Tagging
requests by input positions keeps identical records distinct. The list
of addresses comes back in the original order.
-/
namespace DSA.Machine.Boxing
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box.Sharp

variable {n : ℕ} (X : Instance (Fin n))

theorem tallest_le_iff (H : ℚ) :
    tallest (rows X) ≤ H ↔ 0 ≤ H ∧ ∀ i, X.height i ≤ H := by
  have aux (xs : List ℚ) : xs.foldr max 0 ≤ H ↔ 0 ≤ H ∧ ∀ x ∈ xs, x ≤ H := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [max_le_iff,ih,and_left_comm]
  rw [tallest,aux,rows_eq,List.map_map]
  simp only [List.forall_mem_map,Function.comp_apply,List.mem_finRange,forall_const]

theorem height_le_tallest (i : Fin n) : X.height i ≤ tallest (rows X) :=
  ((tallest_le_iff X _).mp le_rfl).2 i

theorem tallest_pos [Nonempty (Fin n)] : 0 < tallest (rows X) := by
  obtain ⟨i⟩ := ‹Nonempty (Fin n)›
  exact (X.pos i).trans_le (height_le_tallest X i)

theorem tallest_le {H : ℚ} (h : 0 ≤ H) (hx : ∀ i, X.height i ≤ H) :
    tallest (rows X) ≤ H :=
  (tallest_le_iff X _).mpr ⟨h,hx⟩

theorem tallest_le_peak : tallest (rows X) ≤ X.peak :=
  tallest_le X X.peak_nonneg X.height_le_peak

def sharp (xs : List Row) : List ℚ :=
  let h := tallest xs
  let k := Box.Algorithm.level (peak xs) h
  (Layers.sharpPack ((chooseOrder k,h),xs.zipIdx)).map Prod.snd

@[simp] theorem sharp_nil : sharp [] = [] := rfl

theorem sharp_time : ComputableInPolyTime sharp (encList rowCode) outputCode := by
  have hk := level_time.comp (peak_time.prod tallest_time)
  have hp := chooseOrder_time.comp hk
  have ha := Layers.sharpPack_time.comp ((hp.prod tallest_time).prod (zipIdx rowCode))
  exact (ComputableInPolyTime.map (snd encUnary encRat)).comp ha

theorem sharp_eq (hh : 0 < tallest (rows X)) (hx : ∀ i, X.height i ≤ tallest (rows X))
    (hp : 2 ≤ chooseOrder (Box.Algorithm.level X.peak (tallest (rows X)))) :
    sharp (rows X) = List.ofFn (Box.Sharp.pack X
      (chooseOrder (Box.Algorithm.level X.peak (tallest (rows X)))) (tallest (rows X)) (List.finRange n)) := by
  have ht : (rows X).zipIdx = (List.finRange n).map (item X Fin.valEmbedding) := by
    apply List.ext_getElem (by simp [rows])
    intro i hi hj
    simp [rows,item]
  simp only [sharp,peak_eq,ht,Layers.sharpPack_eq X Fin.valEmbedding hp hh (List.nodup_finRange n)
    (fun i _ => hx i),List.map_map]
  rw [List.finRange,List.map_ofFn]
  rfl

end DSA.Machine.Boxing
