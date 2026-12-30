/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.DrawSource

@[expose] public section

/-!
# Descendants of a unit

All slots at a given coordinate in a copy have the same starting mark.
At most 1+2S children can meet this unit. All earlier frames are common
to the whole copy.
-/

namespace DSA.Time
open Finset

theorem coord_inj {M : Finset ℚ} {s t : ℚ} (hs : s ∈ M) (ht : t ∈ M)
    (he : coord M s = coord M t) : s = t := by
  have aux {a b : ℚ} (h : a < b) (hb : b ∈ M) : coord M a < coord M b := by
    refine Int.ofNat_lt.mpr (card_lt_card ?_)
    exact ⟨fun u hu => mem_filter.mpr ⟨(mem_filter.mp hu).1,(mem_filter.mp hu).2.trans h.le⟩,
      fun h' => h.not_ge (mem_filter.mp (h' (mem_filter.mpr ⟨hb,le_rfl⟩))).2⟩
  rcases lt_trichotomy s t with h|h|h
  · exact ((aux h ht).ne he).elim
  · exact h
  · exact ((aux h hs).ne he.symm).elim

end DSA.Time

namespace DSA.Parameters.Trial
open Address Time Finset Reserve

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {y : ι → ℚ} {t v : ℚ} {q : Ranked ι} {d s : ℕ}
    {V W : Node ι} {u : ℤ}

noncomputable abbrev markers (T : Trial X D H) (V : Node ι) :=
  marks T.envelopes (markSize D) V

noncomputable def onUnit (T : Trial X D H) (d : ℕ) (V : Node ι) (u : ℤ) :=
  V.times.filter fun t => T.position d t = u

theorem onUnit_mem : t ∈ T.onUnit d V u ↔ t ∈ V.times ∧ T.position d t = u := mem_filter

theorem markOfUnit (hv : V ∈ T.copies d) (hu : u ∈ T.units d V) :
    ∃ b, ∀ t ∈ T.onUnit d V u, InUnit (T.markers V) b t := by
  obtain ⟨v,hv',rfl⟩ := mem_image.mp hu
  obtain ⟨b,hb,_⟩ := (marked T.envelopes (markSize D) V).cover v hv'
  refine ⟨b,fun t ht => ?_⟩
  obtain ⟨ht,he⟩ := onUnit_mem.mp ht
  obtain ⟨a,ha,_⟩ := (marked T.envelopes (markSize D) V).cover t ht
  rw [position,axis_eq hv ht,axis_eq hv hv'] at he
  rw [coord_inj hb.1 ha.1 (hb.coord_eq.trans (he.symm.trans ha.coord_eq.symm))]
  exact ha

theorem mark_small (hd : 1024 ≤ D) : 2*markSize D ≤ 1 := by
  have hm : D ≤ stages D := Nat.le_self_pow (by decide : 6 ≠ 0) _
  have := stages_pos hd
  rw [markSize,← mul_div_assoc,mul_one,div_le_one (by positivity)]
  exact_mod_cast (show 2 ≤ stages D by omega)

noncomputable def offspring (T : Trial X D H) (d : ℕ) (V : Node ι) (u : ℤ) :
    Finset (Node ι) := by
  classical
  exact (T.copies (d+1)).filter fun W => ∃ t ∈ W.times, t ∈ T.onUnit d V u

theorem offspring_count (hv : V ∈ T.copies d) (hu : u ∈ T.units d V) :
    (T.offspring d V u).card ≤ 1 + 2 * base D := by
  classical
  obtain ⟨b,hb⟩ := markOfUnit hv hu
  have sub : T.offspring d V u ⊆ branches T.envelopes (markSize D) (error D) V b := by
    intro W hw
    obtain ⟨hw,t,ht,hu⟩ := mem_filter.mp hw
    obtain ⟨U,hU,hc⟩ := level_next.mp hw
    obtain rfl := level_unique hU hv ((child_step hc).times ht) (onUnit_mem.mp hu).1
    obtain ⟨a,k,rfl⟩ := (mem_children.mp hc).2
    exact mem_branches.mpr ⟨hc,k,by rw [(hb t hu).unique ((mem_slots _).mp ht).2.1]⟩
  apply (card_le_card sub).trans
  apply (branches_card (markSize_pos T.large) (mark_small T.large) (error_pos T.large)).trans
  have he : 2 / error D = ((2 * base D : ℕ) : ℚ) := by simp [error]
  rw [he,Nat.floor_natCast,add_comm]

theorem sameUnit_ancestors (hv : V ∈ T.copies d) (ht : t ∈ V.times) (ht' : v ∈ V.times)
    (hs : s < d) :
    T.copyAt s t = T.copyAt s v ∧ T.position s t = T.position s v := by
  obtain ⟨W,hw,hh,_⟩ := ancestor hv (show s+1 ≤ d from hs)
  have he := same_parent_copy (show t ∈ (T.copyAt (s+1) v).times by
    rw [copyAt_eq hw (hh ht')]; exact hh ht)
  exact he.2

theorem earlier_copy (hv : V ∈ T.copies d) (ht : t ∈ V.times) (hs : s ≤ d) :
    T.copyAt s t ∈ T.copies s := by
  obtain ⟨W,hw,hh,_⟩ := ancestor hv hs
  rw [copyAt_eq hw (hh ht)]
  exact hw

theorem sameUnit_through (hv : V ∈ T.copies d) (ht : t ∈ T.onUnit d V u)
    (ht' : v ∈ T.onUnit d V u) (hs : s ≤ d) :
    T.copyAt s t = T.copyAt s v ∧ T.position s t = T.position s v := by
  obtain ⟨htv,he⟩ := onUnit_mem.mp ht
  obtain ⟨hv',he'⟩ := onUnit_mem.mp ht'
  rcases hs.eq_or_lt with rfl|hs
  · exact ⟨(copyAt_eq hv htv).trans (copyAt_eq hv hv').symm,he.trans he'.symm⟩
  exact sameUnit_ancestors hv htv hv' hs

theorem copy_grid (y : ι → ℚ) (z : Coins ι D) (hv : V ∈ T.copies d) (ht : t ∈ V.times)
    (ht' : v ∈ V.times) : T.gridState y z t d = T.gridState y z v d := by
  suffices hh : T.prefixFrames y z t d = T.prefixFrames y z v d by rw [gridState,gridState,hh]
  refine List.map_congr_left fun i hi => ?_
  obtain ⟨W,hw,hh,_⟩ := ancestor hv (show i+1 ≤ d from List.mem_range.mp hi)
  have he := (copyAt_eq hw (hh ht)).trans (copyAt_eq hw (hh ht')).symm
  exact frame_same z (he ▸ T.in_copy _ t) he

theorem sameUnit_stop (y : ι → ℚ) (r : RowId D) (hv : V ∈ T.copies d)
    (ht : t ∈ T.onUnit d V u) (ht' : v ∈ T.onUnit d V u) (hs : s ≤ d) :
    T.stopsHere y t r s ↔ T.stopsHere y v r s := by
  obtain ⟨he,hp⟩ := sameUnit_through hv ht ht' hs
  have hh : T.hasCopy s t := ⟨_,earlier_copy hv (onUnit_mem.mp ht).1 hs,T.in_copy _ _⟩
  have hh' : T.hasCopy s v := ⟨_,earlier_copy hv (onUnit_mem.mp ht').1 hs,T.in_copy _ _⟩
  have hf := period_eq (r := r) he (by rw [hp]; exact fun _ => Iff.rfl)
  simp only [stopsHere,hh,hh',he,hf]

theorem sameUnit_draw (y : ι → ℚ) (r : RowId D) (hv : V ∈ T.copies d)
    (ht : t ∈ T.onUnit d V u) (ht' : v ∈ T.onUnit d V u) (hs : s ≤ d) :
    T.lastDraw y t r s = T.lastDraw y v r s := by
  classical
  unfold lastDraw
  congr 1
  exact filter_congr fun i hi => sameUnit_stop y r hv ht ht'
    ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hs)

theorem sameUnit_coin (z : Coins ι D) (r : RowId D) (hv : V ∈ T.copies d)
    (ht : t ∈ T.onUnit d V u) (ht' : v ∈ T.onUnit d V u) (hs : s ≤ d) :
    T.coinAt z t r s = T.coinAt z v r s := by
  obtain ⟨he,hp⟩ := sameUnit_through hv ht ht' hs
  rw [coinAt,coinAt,he,period_eq (r := r) he (by rw [hp]; exact fun _ => Iff.rfl)]

theorem sameUnit_grid (y : ι → ℚ) (z : Coins ι D) (hv : V ∈ T.copies d)
    (ht : t ∈ T.onUnit d V u) (ht' : v ∈ T.onUnit d V u) :
    T.gridState y z t (d+1) = T.gridState y z v (d+1) := by
  obtain ⟨he,hp⟩ := sameUnit_through hv ht ht' le_rfl
  have hh : T.hasCopy d t := ⟨V,hv,(onUnit_mem.mp ht).1⟩
  have hh' : T.hasCopy d v := ⟨V,hv,(onUnit_mem.mp ht').1⟩
  have hσ : T.schedule y z d t = T.schedule y z d v := by
    funext r
    have ep := period_eq (r := r) he (by rw [hp]; exact fun _ => Iff.rfl)
    simp only [schedule,hh,hh',he,ep]
  rw [gridState_succ,gridState_succ,hσ,copy_grid y z hv (onUnit_mem.mp ht).1 (onUnit_mem.mp ht').1]

end DSA.Parameters.Trial
