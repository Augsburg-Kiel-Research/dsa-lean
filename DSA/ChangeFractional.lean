/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeSplit

@[expose] public section

/-!
# A comparison at exact width with fractional assignments
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {X : Instance ι} {y : ι → ℝ} {S A : Finset ι}
    {w v : ι → ι → ℝ} {B H : ℝ} {i j : ι}


variable [Fintype ι] {W Z : ℝ}

namespace Split
variable (C : Split X S W H Z)

def assign (i : ι) : Option (Label (ι := ι) (W := W) (H := H)) → ℝ
  | none => if i ∈ C.keep then 0 else X.height i
  | some r => if i ∈ C.keep then
      if C.key r.1 i = r.2 then share X C.address W r.1 i else 0
    else 0

omit [Fintype ι] in
theorem upper (hi : i ∈ C.keep) :
    C.address i + X.height i ≤ ⌊H/W⌋₊ * W := by
  have hh := (div_lt_iff₀ C.width).mp (Nat.lt_floor_add_one (H/W))
  linarith [(C.inside _ hi).2]

theorem portions : Portions X S C.window C.assign where
  nonneg i _ r := by
    cases r with
    | none => simp only [assign]; split; exact le_rfl; exact (X.height_pos i).le
    | some r =>
      simp only [assign]
      split
      · split
        · exact share_nonneg C.width _ _
        · exact le_rfl
      · exact le_rfl
  sum i _ := by
    rw [Fintype.sum_option,Fintype.sum_prod_type]
    by_cases hi : i ∈ C.keep
    · simpa [assign,hi] using share_sum (C.inside _ hi).1 (C.upper hi)
    · simp [assign,hi]
  allowed i _ r h := by
    simp only [assign] at h
    split at h
    · rename_i hi
      split at h
      · rename_i he
        exact C.contains (mem_filter.mpr ⟨hi,he,h⟩)
      · exact False.elim (lt_irrefl _ h)
    · exact False.elim (lt_irrefl _ h)

theorem rooms (r : Label (ι := ι) (W := W) (H := H)) (t : ℚ) :
    atTime X S C.assign (some r) t ≤ W := by
  let A := (active X S t).filter fun i => i ∈ C.keep
  have hh : ∑ i ∈ A, share X C.address W r.1 i ≤ W :=
    share_room C.width _ (t := t) (fun i hi => (mem_filter.mp (mem_filter.mp hi).1).2)
      (fun i hi j hj => C.space i (mem_filter.mp hi).2 j (mem_filter.mp hj).2)
  apply le_trans _ hh
  unfold A
  rw [sum_filter]
  apply sum_le_sum
  intro i _
  simp only [assign]
  split
  · split
    · exact le_rfl
    · exact share_nonneg C.width _ _
  · exact le_rfl

theorem extra (t : ℚ) : atTime X S C.assign none t ≤ Z := by
  have he : active X (S \ C.keep) t = (active X S t).filter fun i => i ∉ C.keep := by
    ext i
    simp [active,and_assoc,and_left_comm,and_comm]
  apply le_trans _ (C.lost t)
  rw [he,total,sum_filter]
  exact sum_le_sum fun i _ => by by_cases hi : i ∈ C.keep <;> simp [assign,hi]

def comparison : Comparison X S W H Z (Label (ι := ι) (W := W) (H := H)) where
  height := C.height
  cost := C.cost
  windows := C.window
  width _ := W
  start r := r.1.val*W
  wide _ := le_rfl
  valid := C.valid
  apart _ _ hn _ := C.apart hn
  address := C.address
  bounds := C.bounds
  big := C.big
  free _ hi _ _ := C.unblocked hi
  share := C.assign
  portions := C.portions
  rooms := C.rooms
  extra := C.extra

theorem bound {p : Params} (c : Split X (small p X) p.W H Z) : benchmark p X ≤ H+Z :=
  benchmark_le p X c.comparison

end Split
end
end DSA.Batch.Change
