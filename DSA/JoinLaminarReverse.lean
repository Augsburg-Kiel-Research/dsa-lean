/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinLaminarTape

@[expose] public section

/-!
# Placing a laminar family to the right of a pivot

Half-open intervals require a convention at the distinguished
slot. Reverse the order of the endpoints and leave an empty gap
between the images of times at most t and the images of later
times. In the new coordinates the pivot is -t. An original job
starting exactly at t still contains the pivot, and a job ending
at t still avoids it.
-/
namespace DSA.Join.Pivot.Downward.Reverse
open Finset Machine Sparse
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def clock (t x : ℚ) := if x ≤ t then 1-x else -x

theorem anti (t : ℚ) : StrictAnti (clock t) := by
  intro x y h
  unfold clock
  split <;> split <;> linarith

variable {ι : Type} {X Y : Instance ι} {t : ℚ} {i j : ι}

def turn (X : Instance ι) (t : ℚ) : Instance ι where
  start i := clock t (X.stop i)
  stop i := clock t (X.start i)
  height := X.height
  valid i := anti t (X.valid i)
  pos := X.pos

theorem meet : (turn X t).Meet i j ↔ X.Meet i j := by
  simp only [Instance.Meet,turn,(anti t).lt_iff_gt]
  exact and_comm

theorem contains : Contains (turn X t) i j ↔ Contains X i j := by
  simp only [Contains,turn,(anti t).le_iff_ge]
  exact and_comm

variable [Fintype ι]

theorem sides (X : Instance ι) (t : ℚ) :
    side (turn X t) (-t) false = side X t true ∧
    side (turn X t) (-t) true = side X t false := by
  constructor <;> ext i <;> rw [left,right] <;> simp only [turn,clock] <;>
    split <;> constructor <;> intro <;> linarith

theorem peak_le (hh : X.height = Y.height) (hm : ∀ i j, X.Meet i j → Y.Meet i j) :
    X.peak ≤ Y.peak := by
  apply X.peak_le
  intro u
  by_cases hn : (X.live u).Nonempty
  · obtain ⟨i,hi,hmax⟩ := exists_max_image _ Y.start hn
    have hu : X.live u ⊆ Y.live (Y.start i) := by
      intro j hj
      exact Y.mem_live.mpr ⟨hmax _ hj,(hm _ _ (X.meet_of_active
        (X.mem_live.mp hi) (X.mem_live.mp hj))).1⟩
    apply le_trans _ (Y.load_le_peak (Y.start i))
    rw [Instance.load,Instance.load,hh]
    exact sum_le_sum_of_subset_of_nonneg hu (fun j _ _ => (Y.pos j).le)
  · simpa [Instance.load,not_nonempty_iff_eq_empty.mp hn] using Y.peak_nonneg

theorem same_peak (X : Instance ι) (t : ℚ) : (turn X t).peak = X.peak :=
  le_antisymm (peak_le rfl (fun _ _ => meet.mp)) (peak_le rfl (fun _ _ => meet.mpr))

theorem laminar (h : Laminar X (side X t true)) :
    Laminar (turn X t) (side (turn X t) (-t) false) := by
  rw [(sides X t).1]
  exact fun i hi j hj hm => (h i hi j hj (meet.mp hm)).imp contains.mpr contains.mpr

def row (t : ℚ) (x : Row) : Row := (clock t x.2.1,clock t x.1,x.2.2)
def run (p : ℚ × ℚ × List Row) := Downward.run (-p.1,p.2.1,p.2.2.map (row p.1))

theorem clock_time :
    ComputableInPolyTime (fun p : ℚ × ℚ => clock p.1 p.2) (encProd encRat encRat) encRat :=
  ite_decide (rat_le' (snd _ _) (fst _ _)) (rat_sub' (const 1) (snd _ _))
    (rat_neg.comp (snd _ _))

theorem row_time : ComputableInPolyTime (fun p : ℚ × Row => row p.1 p.2)
    (encProd encRat rowCode) rowCode := by
  have ht := fst encRat rowCode
  have hx := snd encRat rowCode
  exact (clock_time.comp (ht.prod hx.snd'.fst')).prod
    ((clock_time.comp (ht.prod hx.fst')).prod hx.snd'.snd')

theorem run_time : ComputableInPolyTime run Downward.dataCode outputCode := by
  have hp := id' (encIn := Downward.dataCode)
  have he := mapWith row_time hp.fst' hp.snd'.snd'
  exact Downward.run_time.comp ((rat_neg.comp hp.fst').prod (hp.snd'.fst'.prod he))

theorem laminarside_right :
    ComputableInPolyTime run Downward.dataCode outputCode ∧
    ∀ {n : ℕ} (X : Instance (Fin n)) {t c : ℚ}, Laminar X (side X t true) → 0 < c →
      (∀ i ∈ side X t false, X.height i = c) →
      packed X (if side X t false = ∅ then X.peak else X.peak+4*width X.peak c+5*c)
        (run (t,c,rows X)) := by
  refine ⟨run_time,?_⟩
  intro n X t c hl hc hr
  have ho : ∀ i ∈ side (turn X t) (-t) true, (turn X t).height i = c := by
    rw [(sides X t).2];exact hr
  have hh := Downward.run_spec (laminar hl) hc ho
  rw [(sides X t).2,same_peak] at hh
  obtain ⟨y,hy,hf⟩ := hh
  have he : (rows X).map (row t) = rows (turn X t) := by
    rw [rows,List.map_ofFn]
    rfl
  refine ⟨y,?_,hf.nonneg,hf.bottom,hf.top,?_⟩
  · simp only [run,he,hy]
  · exact fun _ _ hn hm => hf.sep _ _ hn (meet.mpr hm)

end DSA.Join.Pivot.Downward.Reverse
