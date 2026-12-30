/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.GridScale
public import DSA.Hardness.GridPlace
public import DSA.Hardness.GridMiddlePlace
public import DSA.Hardness.GridFour
public import DSA.Hardness.TestSeat

@[expose] public section

/-!
# The two logarithmic grid reductions

The same array and tree carry either a width-84 suffix or a suffix of
width 840 times the bit length. In both cases each root is issued at its
row event, and all later requests have the original relative start times.
-/

namespace DSA.Hardness.Grid

variable {m q d L a b : ℕ} {I : Type}

def data (hb : 0 < b) (he : 7*b*3^d = 2*a) (S : Prefix I) :
    Middle d a (middle (Block d) d b hb S) where
  parent := middleParent _ d hb S
  size r := (middleParent_height _ d hb S r).trans he

namespace Scale

variable (s : Scale m d L)

theorem output_place (hb : 0 < b) (ha : 0 < a) (he : 7*b*3^d = 2*a)
    (S : Prefix I) (lay : S.Layout m (7*b)) :
    ∃ z, (tape s.pos ha (data hb he S)).Packed z (4*(2*d^2)*a) := by
  rw [s.rooms_eq] at lay
  obtain ⟨y,hp,hx,hi⟩ := middle_tour hb S he lay
  exact place s.pos ha (data hb he S) hp hx hi

theorem output_peak [Fintype I] (hb : 0 < b) (ha : 0 < a) (he : 7*b*3^d = 2*a)
    (S : Prefix I) (hs : S.input.peak = ((m*(7*b) : ℕ) : ℚ)) :
    (tape s.pos ha (data hb he S)).input.peak = ((4*(2*d^2)*a : ℕ) : ℚ) := by
  rw [s.rooms_eq] at hs
  apply peak
  rw [middle_peak (Block d) d hb S hs.le, block_card, he,
    show 2*d^2*(2*a) = 2*(2*d^2)*a by ring]

theorem output_max (hb : 0 < b) (ha : 0 < a) (he : 7*b*3^d = 2*a)
    (S : Prefix I) (hs : S.heightBound (7*b)) :
    (tape s.pos ha (data hb he S)).heightBound (4*a) ∧
      ∃ j, (tape s.pos ha (data hb he S)).height j = 4*a := by
  refine ⟨height_le s.pos ha _ ?_, ⟨initial (corner s.pos),rfl⟩⟩
  have h : S.heightBound (7*b*3^d) :=
    fun i => (hs i).trans (Nat.le_mul_of_pos_right _ (by positivity))
  exact fun i => (middle_max (Block d) d hb S h i).trans (by omega)

include s in
theorem output_jobs [Fintype I] (hb : 0 < b) :
    Fintype.card (Job d ((build (Block d) d b hb).J ⊕ I)) =
      Fintype.card I + 7*m + 1 := by
  have h := middle_jobs (I := I) (Block d) d hb
  have e := twice_rooms (Block d) d
  rw [← s.rooms_eq] at e
  rw [job_card s.pos]
  rw [block_card] at h e
  omega

theorem output_slots (hb : 0 < b) (ha : 0 < a) (he : 7*b*3^d = 2*a) (S : Prefix I) :
    (tape s.pos ha (data hb he S)).T+1 = S.T+1 + 12*d+2 := by
  rw [slots, middle_time]
  omega

theorem small_pos (_s : Scale m d L) : 0 < 42*3^d := by positivity
include s in
theorem large_pos : 0 < 420*L*3^d := by have := s.bits_pos; positivity
include s in
theorem unit_ge : 6 ≤ 210*L := by have := s.bits_pos; omega
include s in
theorem unit_pos : 0 < 120*L := by have := s.bits_pos; omega
theorem small_width (_s : Scale m d L) : 7*12*3^d = 2*(42*3^d) := by ring
theorem large_width (_s : Scale m d L) : 7*(120*L)*3^d = 2*(420*L*3^d) := by ring

variable (v W : Fin 3 → Fin m → Fin q)

def smallTests := GridFour.tests v W L s.rows_pos
def largeCalendar := Tests.compile (Tests.program v W L) q (210*L) s.rows_pos s.unit_ge
def largeTests := (s.largeCalendar v W).tape

def smallData := data (by decide : 0 < 12) s.small_width (s.smallTests v W)
def largeData := data s.unit_pos s.large_width (s.largeTests v W)

def small := tape s.pos s.small_pos (s.smallData v W)
def large := tape s.pos s.large_pos (s.largeData v W)

variable {v W}

theorem small_yes (plan : Plan v W 1) :
    ∃ y, (s.small v W).Packed y (4*(2*d^2)*(42*3^d)) := by
  obtain ⟨lay⟩ := GridFour.layout plan L s.rows_pos
  exact s.output_place (by decide : 0 < 12) s.small_pos s.small_width (s.smallTests v W) lay

theorem large_yes (plan : Plan v W 1) :
    ∃ y, (s.large v W).Packed y (4*(2*d^2)*(420*L*3^d)) := by
  obtain ⟨lay⟩ := Tests.program_layout plan L s.rows_pos s.unit_ge
  rw [show 4*(210*L) = 7*(120*L) by omega] at lay
  exact s.output_place s.unit_pos s.large_pos s.large_width (s.largeTests v W) lay

theorem small_peak_eq (hw : Lists v W) :
    (s.small v W).input.peak = ((4*(2*d^2)*(42*3^d) : ℕ) : ℚ) :=
  s.output_peak (by decide : 0 < 12) s.small_pos s.small_width (s.smallTests v W)
    (GridFour.peak hw L s.rows_pos)

theorem large_peak_eq (hw : Lists v W) :
    (s.large v W).input.peak = ((4*(2*d^2)*(420*L*3^d) : ℕ) : ℚ) := by
  have h := Tests.program_peak hw L s.rows_pos s.unit_ge
  rw [show 4*(210*L) = 7*(120*L) by omega] at h
  exact s.output_peak s.unit_pos s.large_pos s.large_width (s.largeTests v W) h

end Scale
end DSA.Hardness.Grid
