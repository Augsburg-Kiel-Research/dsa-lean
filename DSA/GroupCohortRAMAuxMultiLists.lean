/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxMultiDeck

@[expose] public section

namespace DSA.RAM.UnitHeap.Multi.Data
open Box
variable {B W i j k : ℕ} (D : Data B W)

/-- Items that first enter the carry on this call. -/
def fresh (k j : ℕ) := (List.range D.n).filter fun i => decide (D.col i = k ∧ D.band i = j)
/-- Items carried up to and including this band. -/
def current (k j : ℕ) := (List.range D.n).filter fun i => decide (D.col i = k ∧ j ≤ D.band i)
/-- Items committed to the common list of final boxes. -/
def past (k : ℕ) := (List.range D.n).filter fun i => decide (D.col i < k)

@[simp] theorem mem_fresh : i ∈ D.fresh k j ↔ i < D.n ∧ D.col i = k ∧ D.band i = j := by
  simp [fresh]

@[simp] theorem mem_current : i ∈ D.current k j ↔ i < D.n ∧ D.col i = k ∧ j ≤ D.band i := by
  simp [current]

@[simp] theorem mem_past : i ∈ D.past k ↔ i < D.n ∧ D.col i < k := by simp [past]

theorem fresh_match (hi : i ∈ D.fresh k j) : Match D.p D.H k j (D.X.height i) := by
  obtain ⟨hn,rfl,rfl⟩ := D.mem_fresh.mp hi
  exact (D.round hn).2.2

theorem current_le (k j) : (D.current k j).length ≤ D.n :=
  (List.length_filter_le _ _).trans_eq List.length_range

theorem past_le (k) : (D.past k).length ≤ D.n :=
  (List.length_filter_le _ _).trans_eq List.length_range

theorem current_empty (k) : D.current k D.J = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i hi
  obtain ⟨hi,_,hj⟩ := D.mem_current.mp hi
  exact (D.band_lt hi).not_ge hj

theorem past_empty : D.past (2*D.p) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i hi
  obtain ⟨hi,hj⟩ := D.mem_past.mp hi
  exact (D.round hi).1.not_gt hj

theorem past_full : D.past (4*D.p) = List.range D.n := by
  apply List.filter_eq_self.mpr
  exact fun _ hi => decide_eq_true (D.round (List.mem_range.mp hi)).2.1

theorem current_split (k j) : (D.current k (j+1) ++ D.fresh k j).Perm (D.current k j) := by
  let p := fun i => decide (j+1 ≤ D.band i)
  have he : (D.current k j).filter p = D.current k (j+1) := by
    rw [current,List.filter_filter]
    apply List.filter_congr
    intro i hi
    apply Bool.eq_iff_iff.mpr
    simp [p]
    omega
  have hf : (D.current k j).filter (fun i => !p i) = D.fresh k j := by
    rw [current,List.filter_filter]
    apply List.filter_congr
    intro i hi
    apply Bool.eq_iff_iff.mpr
    simp [p]
    omega
  rw [← he,← hf]
  exact List.filter_append_perm p _

theorem past_split (k) : (D.past k ++ D.current k 0).Perm (D.past (k+1)) := by
  let p := fun i => decide (D.col i < k)
  have he : (D.past (k+1)).filter p = D.past k := by
    rw [past,List.filter_filter]
    apply List.filter_congr
    intro i hi
    apply Bool.eq_iff_iff.mpr
    simp [p]
    omega
  have hf : (D.past (k+1)).filter (fun i => !p i) = D.current k 0 := by
    rw [past,List.filter_filter]
    apply List.filter_congr
    intro i hi
    apply Bool.eq_iff_iff.mpr
    simp [p]
    omega
  rw [← he,← hf]
  exact List.filter_append_perm p _

def jobs : Deck W := ⟨D.n,D.X,D.l,D.r,D.ranked,D.short⟩

def stepWidth (k j) := width D.p D.H k j
def capAt (k : ℕ) : ℕ → ℚ
  | 0 => D.L
  | j+1 => D.stepWidth k j
def rows (k : ℕ) : ℕ → ℕ
  | 0 => k
  | _+1 => 2
def strips (j : ℕ) := accuracy D.p j
def stride (k : ℕ) := k*2^D.J

theorem next_eq (hk : 0 < k) (j) :
    (rows k j:ℚ)*D.stepWidth k j = D.capAt k j := by
  cases j with
  | zero => exact width_unit _ _ hk
  | succ j => simp [rows,stepWidth,capAt,width_double]

theorem size_pos (hk : 0 < k) (j) : 0 < D.stepWidth k j :=
  width_pos D.ppos D.Hpos hk j

theorem cap_pos (hk : 0 < k) (j) : 0 < D.capAt k j := by
  cases j with
  | zero => exact D.Lpos
  | succ j => exact D.size_pos hk j

theorem cap_lim (hk : 0 < k) (j) : D.capAt k j ≤ D.L := by
  cases j with
  | zero => exact le_rfl
  | succ j =>
    exact (div_le_self (by have := D.Lpos;change 0 ≤ D.L/(k:ℚ);positivity)
      (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2))).trans
      (div_le_self D.Lpos.le (by exact_mod_cast hk))

theorem step_eq (hk : 0 < k) (hj : j ≤ D.J) :
    D.stepWidth k j = 2^(D.J-j) * D.L / D.stride k := by
  unfold stepWidth width stride L
  push_cast
  have hs : (2:ℚ)^D.J = 2^(D.J-j)*2^j := by rw [← pow_add,Nat.sub_add_cancel hj]
  rw [hs]
  field_simp

end DSA.RAM.UnitHeap.Multi.Data
