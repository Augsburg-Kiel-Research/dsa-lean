/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMRestoreLift
public import DSA.GroupRoot
@[expose] public section

namespace DSA.RAM.Peak.Restore
open Exact Exact.Term Block Machine.SweepTape
open scoped DSA.RAM.Block

/-! The exact subinstance requested by the grouping algorithm.
The integer endpoint ranks give the required separation by one, and
all recursive calls start inside the domain bounded by 2n. -/

open DSA.Reduction Box.Ordinary Box.Auxiliary Finset

variable {n d : ℕ} [Nonempty (Fin n)] {X : Instance (Fin n)} {ε : ℚ}

theorem assumptions (X : Instance (Fin n)) (hd : 0 < d) :
    Grouping.Assumptions (restricted X d) (tolerance d) := by
  refine ⟨tolerance_pos hd,Parameters.Trial.tau_small (large hd),
    (restricted_peak _ _).trans (normalized_peak _).le,?_,?_⟩
  · intro i
    have hh : (restricted X d).height i ≤ Parameters.tiny (degree d) :=
      (mem_small (X := normalized X d) (D := degree d)).mp i.property
    apply hh.trans_eq
    simp [Parameters.tiny,Parameters.tinyDen,tolerance,Parameters.tau]
  intro i
  change (Near.left X i.val:ℚ) + 1 ≤ (Near.right X i.val:ℚ)
  exact_mod_cast (show Near.left X i.val + 1 ≤ Near.right X i.val from
    (Near.left_lt_right X i.val i.val).mpr (X.valid i.val))

theorem domain (X : Instance (Fin n)) (d : ℕ) (i : ↥(selected X d)) :
    0 ≤ (restricted X d).start i ∧ (restricted X d).stop i ≤ ↑(2*n:ℕ) := by
  change 0 ≤ (Near.left X i.val:ℚ) ∧ (Near.right X i.val:ℚ) ≤ _
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast (Near.right_lt X i.val).le⟩

def grouping (X : Instance (Fin n)) (d : ℕ) :=
  Grouping.compute (restricted X d) (subtag (selected X d)) (tolerance d)
    (ordered (selected X d)) (2*n)

theorem grouping_bounds (X : Instance (Fin n)) (hd : 0 < d) :
    (grouping X d).records ≤ 4*(2*n+1).size*n ∧
      ((grouping X d).widest:ℚ)*(tolerance d)^18 ≤ 2 := by
  let S := selected X d
  obtain ⟨hc,hw,_⟩ := Grouping.compute_spec (subtag S) (assumptions X hd)
    (ordered_nodup S) (ordered_all S) (domain X d)
  have hl : (ordered S).length ≤ n := by
    simpa [ordered] using (Finset.card_le_univ S)
  exact ⟨hc.trans (Nat.mul_le_mul_left _ hl),hw⟩

theorem grouped (X : Instance (Fin n)) (he : 0 < ε) (h1 : ε ≤ 1) (hd : 1/ε ≤ d) :
    let S := selected X d
    let W := restricted X d
    let hd' : 0 < d := by exact_mod_cast (one_div_pos.mpr he).trans_le hd
    let ht := tolerance_pos hd'
    ∃ (rs : List ↥S) (gs : List (List ↥S)) (r : ↥S → ℕ)
      (P : Plan W (tolerance d) univ rs.toFinset (Machine.Tiny.labels gs)),
      let Y := Box.combine (P.boxes ht) (intervals W rs.toFinset r ht)
      (grouping X d).out = Machine.Tiny.Forest.answer W (subtag S) rs gs r ∧
      Box.Compressed W (tolerance d) univ Y ∧
      Box.Compressed (normalized X d) (tolerance d) S Y ∧ Certified X ε hd' Y := by
  let S := selected X d
  have hd' : 0 < d := by exact_mod_cast (one_div_pos.mpr he).trans_le hd
  obtain ⟨rs,gs,r,P,ho,hc⟩ := Grouping.compression (subtag S) (assumptions X hd')
    (ordered_nodup S) (ordered_all S) (domain X d)
  exact ⟨rs,gs,r,P,ho,hc,subtype_compressed (tolerance_pos hd') hc,certified he h1 hd hc⟩

end DSA.RAM.Peak.Restore
