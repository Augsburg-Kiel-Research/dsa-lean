/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveTransferSupport

/-!
# Home rows and their exact widths on the atomic mesh
-/

@[expose] public section

namespace DSA.Reserve.Mesh

open Parameters Parameters.Trial

variable {D : ℕ} (M : Mesh D)

def perRow := M.block 0 * (2*(base D)^6)

theorem row_split : rows (base D) * M.perRow = M.n := by
  rw [perRow,mul_comm (M.block 0),← mul_assoc]
  simpa [cells,count] using M.split 0

theorem perRow_pos : 0 < M.perRow := by
  have hn := M.pos
  rw [← M.row_split] at hn
  exact Nat.pos_of_mul_pos_left hn

theorem point_scaled (x : M.Atom) :
    M.point x * (rows (base D) : ℚ) = (x.val : ℚ) / M.perRow := by
  have hn : (0 : ℚ) < M.n := Nat.cast_pos.mpr M.pos
  have hr : (0 : ℚ) < M.perRow := Nat.cast_pos.mpr M.perRow_pos
  have he : (rows (base D) : ℚ) * M.perRow = M.n := by exact_mod_cast M.row_split
  rw [point,div_mul_eq_mul_div,div_eq_div_iff hn.ne' hr.ne',mul_assoc,he]

theorem row_eq {r : ℕ} {x : M.Atom} :
    (M.rowId x).val = r ↔ low D r ≤ M.point x ∧ M.point x < Parameters.Trial.high D r := by
  have hr : (0 : ℚ) < rows (base D) := Nat.cast_pos.mpr (rows_pos M.large)
  have hp : (0 : ℚ) < M.perRow := Nat.cast_pos.mpr M.perRow_pos
  rw [low,Parameters.Trial.high,div_le_iff₀ hr,lt_div_iff₀ hr,M.point_scaled,
    le_div_iff₀ hp,div_lt_iff₀ hp,← Nat.cast_one,← Nat.cast_add,← Nat.cast_mul,
    ← Nat.cast_mul,Nat.cast_le,Nat.cast_lt]
  change x.val / M.block 0 / (2*(base D)^6) = r ↔ _
  rw [Nat.div_div_eq_div_mul]
  change x.val / M.perRow = r ↔ _
  constructor
  · intro h
    rw [← h]
    exact ⟨(Nat.le_div_iff_mul_le M.perRow_pos).mp le_rfl,
      (Nat.div_lt_iff_lt_mul M.perRow_pos).mp (Nat.lt_succ_self _)⟩
  · exact fun h => Nat.div_eq_of_lt_le h.1 h.2

def rowAtoms (r : RowId D) := Finset.univ.filter fun x => M.rowId x = r

theorem row_width (r : RowId D) :
    Demand.width M.mass (M.rowAtoms r) = 1 / (rows (base D) : ℚ) := by
  have he : M.rowAtoms r = M.segment (low D r.val) (Parameters.Trial.high D r.val) := by
    ext x
    simp [rowAtoms,M.mem_segment,Fin.ext_iff,M.row_eq]
  have hr : (0 : ℚ) < rows (base D) := Nat.cast_pos.mpr (rows_pos M.large)
  have hscale : (rows (base D) : ℚ) * M.perRow = M.n := by exact_mod_cast M.row_split
  have hl : M.exactAt (low D r.val) :=
    ⟨r.val * M.perRow,by rw [low,← hscale,← mul_assoc,div_mul_cancel₀ _ hr.ne',Nat.cast_mul]⟩
  have hh : M.exactAt (Parameters.Trial.high D r.val) := by
    refine ⟨(r.val+1)*M.perRow,?_⟩
    rw [Parameters.Trial.high,← hscale,← mul_assoc,div_mul_cancel₀ _ hr.ne',Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [he,M.segment_width hl hh]
  · unfold Parameters.Trial.high low
    ring
  · exact div_le_div_of_nonneg_right (by simp) hr.le
  · rw [Parameters.Trial.high,div_le_one hr]
    exact_mod_cast r.isLt

end DSA.Reserve.Mesh

namespace DSA.Parameters.Trial

open Reserve

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {y : ι → ℚ}

theorem Witness.row_atom (h : T.Witness y) {i : ι} (hs : ¬ T.straddles y i)
    {x : T.Atom y} (hx : x ∈ T.strip y i) : (T.mesh y).rowId x = serial D (h.home i) := by
  obtain ⟨ha,hb⟩ := (T.mem_strip y).mp hx
  apply Fin.ext
  rw [h.home_index,(T.mesh y).row_eq]
  exact ⟨(h.row i).2.1.trans ha,hb.trans_le (le_of_not_gt hs)⟩

end DSA.Parameters.Trial
