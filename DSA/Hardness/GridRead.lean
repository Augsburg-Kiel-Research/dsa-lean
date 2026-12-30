/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.GridRooms
public import DSA.Hardness.GridScaleLoss
public import DSA.Hardness.GridScaleGap
public import DSA.Hardness.GridCapacityRead
public import DSA.Hardness.GridFourRead

@[expose] public section

/-!
# Matching recovery at the two array scales
-/

namespace DSA.Hardness.Grid.Scale

variable {m q d L : ℕ} (s : Scale m d L) {v W : Fin 3 → Fin m → Fin q}

theorem small_read (hq : q ≤ m) (hw : Lists v W) :
    ∀ D y, (s.small v W).Packed y (4*(2*d^2)*(42*3^d)+D) →
      ∃ M : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑M) ∧
        q ≤ M.card + 16*L*D + 25*(3^d+1) := by
  intro D y hp
  obtain ⟨z,A,h,loss⟩ := s.read_rooms (by decide : 0 < 12) s.small_pos s.small_width
    (s.smallTests v W) (D := D) (y := y) hp
  obtain ⟨M,inj,size⟩ := GridFour.matching_bound hq s.width hw s.rows_pos
    (by have := s.bits_ge; omega) (y := z) h
  have := s.small_loss loss
  exact ⟨M,inj,by omega⟩

theorem large_read (hq : q ≤ m) (hw : Lists v W) :
    ∀ D y, (s.large v W).Packed y (4*(2*d^2)*(420*L*3^d)+D) →
      ∃ M : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑M) ∧
        q ≤ M.card + 11*D + 75*(3^d+1) := by
  intro D y hp
  obtain ⟨z,A,h,loss⟩ := s.read_rooms s.unit_pos s.large_pos s.large_width
    (s.largeTests v W) (D := D) (y := y) hp
  rw [show 7*(120*L) = 4*(210*L) by omega] at h
  obtain ⟨M,inj,size⟩ := Capacity.program_matching (hm := s.rows_pos) (hu := s.unit_ge)
    (y := z) h hq s.width hw s.bits_pos
  have := s.large_loss loss
  exact ⟨M,inj,by omega⟩

end DSA.Hardness.Grid.Scale
