/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReservePhysical
public import DSA.AddressGrid

/-!
# Finite atoms for the comparison strip

The comparison uses rational addresses, so one finite equal-width
partition suffices for all levels and all envelope endpoints. The size of
this partition has no effect on the search. Only the cells, indexed in
`Address.Cell`, become destinations in the search.
-/

@[expose] public section

namespace DSA.Reserve

open Finset Parameters

structure Mesh (D : ℕ) where
  large : 1024 ≤ D
  n : ℕ
  pos : 0 < n
  exact_grid : count (base D) (D+1) ∣ n

namespace Mesh

variable {D : ℕ} (M : Mesh D)

abbrev Atom := Fin M.n

def mass (_ : M.Atom) : ℚ := 1 / (M.n : ℚ)

def point (x : M.Atom) : ℚ := (x.val : ℚ) / M.n

def segment (l r : ℚ) := univ.filter fun x : M.Atom => l ≤ M.point x ∧ M.point x < r

def exactAt (l : ℚ) := ∃ k : ℕ, l * M.n = k

theorem mass_pos (x : M.Atom) : 0 < M.mass x := by
  have := M.pos
  unfold mass
  positivity

theorem total : ∑ x, M.mass x = 1 := by
  have hn : (M.n : ℚ) ≠ 0 := by exact_mod_cast M.pos.ne'
  simp [mass,Atom,hn]

theorem exact_of_den {l : ℚ} (hl : 0 ≤ l) (hd : l.den ∣ M.n) : M.exactAt l := by
  obtain ⟨k,hk⟩ := hd
  refine ⟨l.num.toNat * k,?_⟩
  rw [hk,Nat.cast_mul,← mul_assoc,Rat.mul_den_eq_num,Nat.cast_mul]
  have h : (l.num.toNat : ℚ) = (l.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hl)
  rw [h]

theorem exact_add {a b : ℚ} (ha : M.exactAt a) (hb : M.exactAt b) : M.exactAt (a+b) := by
  obtain ⟨k,hk⟩ := ha
  obtain ⟨m,hm⟩ := hb
  exact ⟨k+m,by rw [add_mul,hk,hm,Nat.cast_add]⟩

theorem mem_segment {l r : ℚ} {x : M.Atom} :
    x ∈ M.segment l r ↔ l ≤ M.point x ∧ M.point x < r := by simp [segment]

theorem point_mono : Monotone M.point := by
  intro x y h
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

theorem convex_segment (l r : ℚ) : interval (M.segment l r) := by
  intro x y z hx hz hxy hyz
  exact M.mem_segment.mpr ⟨(M.mem_segment.mp hx).1.trans (M.point_mono hxy),
    (M.point_mono hyz).trans_lt (M.mem_segment.mp hz).2⟩

theorem segment_width {l r : ℚ} (hl : M.exactAt l) (hr : M.exactAt r)
    (hle : l ≤ r) (ht : r ≤ 1) : Demand.width M.mass (M.segment l r) = r-l := by
  obtain ⟨a,ha⟩ := hl
  obtain ⟨b,hb⟩ := hr
  have hn : (0 : ℚ) < M.n := Nat.cast_pos.mpr M.pos
  have hab : a ≤ b := by
    apply (Nat.cast_le (α := ℚ)).mp
    rw [← ha,← hb]
    exact mul_le_mul_of_nonneg_right hle hn.le
  have hbn : b ≤ M.n := by
    apply (Nat.cast_le (α := ℚ)).mp
    rw [← hb]
    exact mul_le_of_le_one_left hn.le ht
  have iff (x : M.Atom) : x ∈ M.segment l r ↔ x.val ∈ Ico a b := by
    rw [M.mem_segment,point,le_div_iff₀ hn,div_lt_iff₀ hn,ha,hb,
      Nat.cast_le,Nat.cast_lt,mem_Ico]
  have eq : (M.segment l r).card = (Ico a b).card := by
    refine card_bij (fun x _ => x.val) (fun x h => (iff x).mp h)
      (fun _ _ _ _ h => Fin.ext h) ?_
    intro x hx
    let i : M.Atom := ⟨x, (mem_Ico.mp hx).2.trans_le hbn⟩
    exact ⟨i,(iff i).mpr hx,rfl⟩
  simp only [Demand.width,mass,sum_const,nsmul_eq_mul,eq,Nat.card_Ico,Nat.cast_sub hab,
    ← ha,← hb]
  field_simp

def cells (j : ℕ) := count (base D) (min j (D+1))

def block (j : ℕ) := M.n / cells (D := D) j

def index (j : ℕ) (x : M.Atom) := x.val / M.block j

include M in
theorem cells_pos (j : ℕ) : 0 < cells (D := D) j :=
  count_pos (Address.base_pos M.large) _

theorem divides (j : ℕ) : cells (D := D) j ∣ M.n :=
  dvd_trans (mul_dvd_mul_left _ (pow_dvd_pow _ (min_le_right j (D+1)))) M.exact_grid

theorem split (j : ℕ) : cells (D := D) j * M.block j = M.n :=
  Nat.mul_div_cancel' (M.divides j)

theorem block_pos (j : ℕ) : 0 < M.block j := by
  have h := M.pos
  rw [← M.split j] at h
  exact Nat.pos_of_mul_pos_left h

theorem index_lt (j : ℕ) (x : M.Atom) : M.index j x < cells (D := D) j := by
  rw [index,Nat.div_lt_iff_lt_mul (M.block_pos j),M.split]
  exact x.isLt

theorem index_mono (j : ℕ) : Monotone (M.index j) :=
  fun _ _ h => Nat.div_le_div_right h

theorem index_nested {i j : ℕ} (h : i ≤ j) {x y : M.Atom}
    (he : M.index j x = M.index j y) : M.index i x = M.index i y := by
  have hd : cells (D := D) i ∣ cells (D := D) j :=
    mul_dvd_mul_left _ (pow_dvd_pow _ (min_le_min_right _ h))
  obtain ⟨k,hk⟩ := hd
  have eq : M.block i = M.block j * k := by
    apply Nat.eq_of_mul_eq_mul_left (M.cells_pos i)
    rw [M.split, mul_comm (M.block j), ← mul_assoc, ← hk,M.split]
  simp only [index,eq,← Nat.div_div_eq_div_mul]
  exact congrArg (· / k) he

def atLevel (j : Fin (D+2)) (x : M.Atom) : Address.Cell D :=
  ⟨j,⟨M.index j.val x,by
    simpa [cells,min_eq_left (show j.val ≤ D+1 by omega)] using M.index_lt j.val x⟩⟩

def row (earlier : M.Atom → Prop) : Row M.Atom where
  cell := M.index
  nested _ _ h _ _ he := M.index_nested h he
  convex j _ _ _ h₁ h₂ he := le_antisymm (M.index_mono j h₁) ((M.index_mono j h₂).trans_eq he.symm)
  earlier := earlier

theorem scale {j : ℕ} (hj : j ≤ D+1) :
    Scales.w (base D) j * M.n = M.block j := by
  have hc : (0 : ℚ) < count (base D) j := Nat.cast_pos.mpr
    (count_pos (Address.base_pos M.large) _)
  have he : count (base D) j * M.block j = M.n := by
    simpa [cells,min_eq_left hj] using M.split j
  rw [Scales.w,div_mul_eq_mul_div,one_mul,div_eq_iff hc.ne',mul_comm]
  exact_mod_cast he.symm

def fiber (j k : ℕ) := univ.filter fun x => M.index j x = k

theorem mem_fiber {x : M.Atom} {j k : ℕ} :
    x ∈ M.fiber j k ↔ M.index j x = k := by simp [fiber]

theorem fiber_eq (c : Address.Cell D) :
    M.fiber c.1.val c.2.val =
    M.segment (Address.bottom c) (Address.bottom c + Address.cellWidth c) := by
  have hn : (0 : ℚ) < M.n := Nat.cast_pos.mpr M.pos
  have hb : Address.cellWidth c * M.n = M.block c.1.val := M.scale (by omega)
  ext x
  rw [M.mem_fiber,M.mem_segment,point,le_div_iff₀ hn,div_lt_iff₀ hn,
    Address.bottom,← add_one_mul,mul_assoc,mul_assoc,hb,← Nat.cast_one,← Nat.cast_add,
    ← Nat.cast_mul,← Nat.cast_mul,Nat.cast_le,Nat.cast_lt,index]
  constructor
  · intro h
    rw [← h]
    exact ⟨(Nat.le_div_iff_mul_le (M.block_pos _)).mp le_rfl,
      (Nat.div_lt_iff_lt_mul (M.block_pos _)).mp (Nat.lt_succ_self _)⟩
  · rintro ⟨hl,hr⟩
    exact Nat.div_eq_of_lt_le hl hr

theorem fiber_width (c : Address.Cell D) :
    Demand.width M.mass (M.fiber c.1.val c.2.val) = Address.cellWidth c := by
  have hb : Address.cellWidth c * M.n = M.block c.1.val := M.scale (by omega)
  have hl : M.exactAt (Address.bottom c) :=
    ⟨c.2.val * M.block c.1.val,by rw [Address.bottom,mul_assoc,hb,Nat.cast_mul]⟩
  have hr := M.exact_add hl ⟨_,hb⟩
  rw [M.fiber_eq,M.segment_width hl hr
    (le_add_of_nonneg_right (Address.cell_pos M.large c).le) (Address.cell_le M.large c)]
  ring

theorem width_at {j : ℕ} (hj : j ≤ D+1) (x : M.Atom) :
    Demand.width M.mass (M.fiber j (M.index j x)) = Scales.w (base D) j :=
  M.fiber_width (M.atLevel ⟨j,by omega⟩ x)

theorem inside (j : Fin (D+2)) (x : M.Atom) :
    Address.bottom (M.atLevel j x) ≤ M.point x ∧ M.point x <
      Address.bottom (M.atLevel j x) + Address.cellWidth (M.atLevel j x) := by
  rw [← M.mem_segment, ← M.fiber_eq,M.mem_fiber]
  rfl

end Mesh
end DSA.Reserve
