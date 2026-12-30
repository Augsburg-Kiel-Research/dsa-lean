/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveLifetime

/-!
# Neighborhood widths on the atomic mesh

Distances are counted in atoms. The radius is exactly the largest
permitted gap width, expressed as a whole number of level j+1 cells.
This avoids any loss through rounding a neighborhood to the mesh.
-/

@[expose] public section

namespace DSA.Reserve.Mesh

open Finset Parameters

variable {D : ℕ} (M : Mesh D)

def radius (i : Fin D) := (4 * (base D)^56) * M.block (i.val+2)

def near (k r : ℕ) := univ.filter fun x : M.Atom => x.val ≤ k+r ∧ k ≤ x.val+r

theorem mem_near {x : M.Atom} {k r : ℕ} :
    x ∈ M.near k r ↔ x.val ≤ k+r ∧ k ≤ x.val+r := by simp [near]

theorem near_card (k r : ℕ) : (M.near k r).card ≤ 2*r+1 := by
  apply le_trans (b := (Icc (k-r) (k+r)).card)
  · apply card_le_card_of_injOn (fun x => x.val) _ (fun _ _ _ _ h => Fin.ext h)
    intro x hx
    obtain ⟨hl,hr⟩ := M.mem_near.mp hx
    exact mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr hr,hl⟩
  · rw [Nat.card_Icc]; omega

theorem width_count (s : Finset M.Atom) :
    Demand.width M.mass s = (s.card : ℚ) / M.n := by
  simp [Demand.width,mass,div_eq_mul_inv]

theorem fiber_card {j : ℕ} (hj : j ≤ D+1) (x : M.Atom) :
    (M.fiber j (M.index j x)).card = M.block j := by
  have hn : (0 : ℚ) < M.n := Nat.cast_pos.mpr M.pos
  have h := M.width_at hj x
  rw [M.width_count,div_eq_iff hn.ne',M.scale hj] at h
  exact_mod_cast h

theorem radius_eq (i : Fin D) : Scales.upper (base D) i.val * M.n = M.radius i := by
  rw [Scales.upper_next (Address.base_pos M.large),mul_assoc,M.scale (by omega)]
  simp [radius]

theorem radius_pos (i : Fin D) : 0 < M.radius i :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Address.base_pos M.large))) (M.block_pos _)

theorem radius_fine (i : Fin D) : M.block (i.val+2) ≤ M.radius i :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.pow_pos (Address.base_pos M.large)))

theorem radius_current (i : Fin D) : M.block (i.val+1) ≤ M.radius i := by
  have hp := Address.base_pos M.large
  have hs : (1 : ℚ) ≤ base D := by exact_mod_cast (show 1 ≤ base D from hp)
  have hw := Scales.w_pos hp (i.val+1)
  have hu : Scales.w (base D) (i.val+1) ≤ Scales.upper (base D) i.val := by
    rw [Scales.upper,Scales.band]
    exact (le_mul_of_one_le_left hw.le (by linarith : (1:ℚ) ≤ 2*base D)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hs))
  have h := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℚ) M.n)
  rw [M.scale (by omega),M.radius_eq] at h
  exact_mod_cast h

theorem index_bounds (j : ℕ) (x : M.Atom) :
    M.index j x * M.block j ≤ x.val ∧ x.val < (M.index j x + 1) * M.block j :=
  ⟨(Nat.le_div_iff_mul_le (M.block_pos j)).mp le_rfl,
    (Nat.div_lt_iff_lt_mul (M.block_pos j)).mp (Nat.lt_succ_self _)⟩

theorem cell_close {j : ℕ} {x y : M.Atom} (he : M.index j x = M.index j y) :
    x.val < y.val + M.block j := by
  have ha := (M.index_bounds j x).2
  rw [he,add_mul,one_mul] at ha
  exact ha.trans_le (Nat.add_le_add_right (M.index_bounds j y).1 _)

theorem gap_card {i : Fin D} {s : Finset M.Atom}
    (hs : Demand.width M.mass s ≤ Scales.upper (base D) i.val) : s.card ≤ M.radius i := by
  rw [M.width_count,div_le_iff₀ (Nat.cast_pos.mpr M.pos),M.radius_eq] at hs
  exact_mod_cast hs

theorem interval_count {s : Finset M.Atom} (h : interval s)
    {x y : M.Atom} (hx : x ∈ s) (hy : y ∈ s) : y.val < x.val + s.card := by
  have he : (Icc x.val y.val).card ≤ s.card := by
    apply card_le_card_of_injOn
      (fun z => if hz : z < M.n then (⟨z,hz⟩ : M.Atom) else x)
    · intro z hz
      obtain ⟨ha,hb⟩ := mem_Icc.mp hz
      dsimp only
      rw [dite_eq_left (hb.trans_lt y.isLt)]
      exact h hx hy ha hb
    · intro z hz w hw he
      dsimp only at he
      rw [dite_eq_left ((mem_Icc.mp hz).2.trans_lt y.isLt),
        dite_eq_left ((mem_Icc.mp hw).2.trans_lt y.isLt)] at he
      exact congrArg Fin.val he
  rw [Nat.card_Icc] at he
  omega

def boundaries (i : Fin D) :=
  (range (count (base D) i.val + 1)).biUnion fun k =>
    M.near (k*M.block i.val) (2*M.radius i)

include M in
theorem count_two (i : Fin D) : 2 ≤ count (base D) i.val := by
  have hs : 0 < base D := Address.base_pos M.large
  have hr : 0 < rows (base D) := Trial.rows_pos M.large
  unfold count
  exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos hs)).trans
    ((Nat.le_mul_of_pos_left _ hr).trans (Nat.le_mul_of_pos_right _ (by positivity)))

theorem boundaries_count (i : Fin D) :
    (M.boundaries i).card ≤ 8 * count (base D) i.val * M.radius i := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (s := range (count (base D) i.val + 1))
    (fun k _ => M.near_card (k*M.block i.val) (2*M.radius i))).trans
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
  have hc := M.count_two i
  have hr := M.radius_pos i
  nlinarith

theorem boundaries_width (i : Fin D) :
    Demand.width M.mass (M.boundaries i) ≤ 8 / (base D : ℚ)^42 := by
  rw [M.width_count]
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr (M.boundaries_count i))
    (Nat.cast_nonneg _)).trans
  have hs := Address.base_pos M.large
  have hc := count_pos hs i.val
  have hn := M.pos
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,← M.radius_eq,Scales.upper_eq hs,Scales.w]
  field_simp
  exact le_rfl

theorem interior {i : Fin D} {x : M.Atom} (h : x ∉ M.boundaries i) :
    M.index i.val x * M.block i.val + 2*M.radius i < x.val ∧
    x.val + 2*M.radius i < (M.index i.val x + 1) * M.block i.val := by
  have hh (k : ℕ) (hk : k ≤ count (base D) i.val) :
      ¬ (x.val ≤ k*M.block i.val + 2*M.radius i ∧ k*M.block i.val ≤ x.val + 2*M.radius i) :=
    fun he => h (mem_biUnion.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_le hk),M.mem_near.mpr he⟩)
  have hc : M.index i.val x < count (base D) i.val := by
    simpa [cells,min_eq_left (show i.val ≤ D+1 by omega)] using M.index_lt i.val x
  have h₁ := hh _ hc.le
  have h₂ := hh _ (show M.index i.val x + 1 ≤ count (base D) i.val from hc)
  obtain ⟨hl,hr⟩ := M.index_bounds i.val x
  omega

theorem interior_parent {i : Fin D} {x z : M.Atom} (h : x ∉ M.boundaries i)
    (hz : z ∈ M.near x.val (2*M.radius i)) : M.index i.val z = M.index i.val x := by
  obtain ⟨hl,hr⟩ := M.interior h
  obtain ⟨h₁,h₂⟩ := M.mem_near.mp hz
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

def grow (i : Fin D) (s : Finset M.Atom) :=
  (s.image (M.index (i.val+2))).biUnion fun k =>
    M.near (k*M.block (i.val+2)) (3*M.radius i)

theorem grow_mem {i : Fin D} {x y : M.Atom} {s : Finset M.Atom}
    (hy : y ∈ s) (h : y ∈ M.near x.val (2*M.radius i)) : x ∈ M.grow i s := by
  refine mem_biUnion.mpr ⟨_,mem_image_of_mem _ hy,M.mem_near.mpr ?_⟩
  have hb := M.radius_fine i
  obtain ⟨hl,hr⟩ := M.index_bounds (i.val+2) y
  rw [add_mul,one_mul] at hr
  obtain ⟨h₁,h₂⟩ := M.mem_near.mp h
  omega

theorem grow_count (i : Fin D) (s : Finset M.Atom)
    (hall : ∀ x ∈ s, ∀ y, M.index (i.val+2) x = M.index (i.val+2) y → y ∈ s) :
    (M.grow i s).card ≤ (1+32*(base D)^56) * s.card := by
  let j := i.val+2
  let K := s.image (M.index j)
  have he : K.biUnion (M.fiber j) ⊆ s := by
    intro x hx
    obtain ⟨k,hk,hx⟩ := mem_biUnion.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
    exact hall z hz x (M.mem_fiber.mp hx).symm
  have hd : Set.PairwiseDisjoint (↑K) (M.fiber j) := by
    intro k _ l _ hkl
    exact disjoint_left.mpr fun x hx hy => hkl ((M.mem_fiber.mp hx).symm.trans (M.mem_fiber.mp hy))
  have hs : K.card * M.block j ≤ s.card := by
    apply le_trans _ (card_le_card he)
    rw [card_biUnion hd,← Nat.nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro k hk
    obtain ⟨x,_,rfl⟩ := mem_image.mp hk
    exact (M.fiber_card (show j ≤ D+1 by unfold j; omega) x).ge
  apply card_biUnion_le.trans
  apply (sum_le_sum (s := K) (fun k _ => M.near_card (k*M.block j) (3*M.radius i))).trans
  rw [sum_const,nsmul_eq_mul,Nat.cast_id]
  apply le_trans _ (Nat.mul_le_mul_left _ hs)
  rw [mul_left_comm _ K.card]
  apply Nat.mul_le_mul_left
  have hb : 1 ≤ M.block j := M.block_pos j
  change 2 * (3 * (4 * (base D)^56 * M.block j)) + 1 ≤ _
  rw [add_mul,one_mul]
  linarith [Nat.zero_le ((base D)^56 * M.block j)]

theorem grow_width (i : Fin D) (s : Finset M.Atom)
    (hall : ∀ x ∈ s, ∀ y, M.index (i.val+2) x = M.index (i.val+2) y → y ∈ s) :
    Demand.width M.mass (M.grow i s) ≤ (1+32*(base D : ℚ)^56) * Demand.width M.mass s := by
  rw [M.width_count,M.width_count,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast M.grow_count i s hall

end DSA.Reserve.Mesh
