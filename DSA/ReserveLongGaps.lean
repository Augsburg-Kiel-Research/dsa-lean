/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveShortGaps

/-!
# Charging omitted atoms to ends of old gaps

Use the earlier copy at the comparison slot itself. This common list of
maximal gaps works in all rows. Any gap selected in one earlier period
has both guards at that slot and cannot partially intersect one of the
maximal gaps there.
-/

@[expose] public section

namespace DSA.Parameters.Trial

open Finset Reserve Time

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H) (y : ι → ℚ) (d : ℕ) (t : ℚ) (i : Fin D)

noncomputable def longGaps : Finset (Finset (T.Atom y)) := by
  classical
  exact univ.filter fun s => (T.region y d {t}).Gap (i.val+2) s ∧
    Scales.upper (base D) i.val < Demand.width (T.mesh y).mass s

noncomputable def longEnds :=
  (T.longGaps y d t i).biUnion ((T.region y d {t}).fringe (i.val+1))

theorem ends_width :
    Demand.width (T.mesh y).mass (T.longEnds y d t i) ≤ 1 / (base D : ℚ)^7 := by
  classical
  have hw (x) := ((T.mesh y).mass_pos x).le
  have hs := Address.base_pos T.large
  rw [← Scales.fringe_ratio hs i.val]
  apply (Demand.width_union hw _ _).trans
  apply Demand.fringe_budget (T.region y d {t}) (i.val+1) (T.longGaps y d t i) _
    hw (T.mesh y).total.le (Scales.upper_pos hs i.val) (Scales.w_pos hs _).le
  · intro s hs
    exact (mem_filter.mp hs).2.2.le
  · intro x
    have eq : (univ.filter fun r => (T.region y d {t}).cell (i.val+1) x =
          (T.region y d {t}).cell (i.val+1) r) =
          (T.mesh y).fiber (i.val+1) ((T.mesh y).index (i.val+1) x) := by
      ext r
      simp only [mem_filter,mem_univ,true_and,Mesh.mem_fiber]
      exact eq_comm
    rw [eq,(T.mesh y).width_at (by omega)]
  · intro s hs
    exact (mem_filter.mp hs).2.1

variable {T y d t i} {P Q : Finset ℚ} {s g : Finset (T.Atom y)}
    {x : T.Atom y} {e : ℕ}

theorem chosen_contains (h : T.chosen y d P i g) (ht : t ∈ P)
    (hs : (T.region y d {t}).Gap (i.val+2) s) (hsg : ∃ x ∈ s, x ∈ g) : s ⊆ g := by
  obtain ⟨_,_,_,l,r,hg⟩ := h
  have absent (x : T.Atom y) (hx : x ∈ s) : ¬T.previous y d t x :=
    fun hp => hs.free x hx ⟨x,⟨t,mem_singleton_self _,hp⟩,rfl⟩
  have miss (w : T.Atom y) (hw : ∃ a ∈ T.adjacent y i w, T.previous y d t a)
      (x : T.Atom y) (hx : x ∈ s) : x ∉ T.adjacent y i w := by
    obtain ⟨a,ha,hp⟩ := hw
    intro he
    exact hs.free x hx ⟨a,⟨t,mem_singleton_self _,hp⟩,
      ((T.mesh y).mem_fiber.mp he).trans ((T.mesh y).mem_fiber.mp ha).symm⟩
  intro x hx
  have h := (hg.guards ht).inside hs.convex hsg absent hx
  exact (mem_union.mp ((mem_union.mp h).resolve_right (miss r (hg.live_right _ ht) x hx))).resolve_right
    (miss l (hg.live_left _ ht) x hx)

theorem chosen_free_before (h : T.chosen y e Q i g) (ht : t ∈ Q) (hd : d ≤ e) :
    (T.region y d {t}).free (i.val+2) g := by
  intro x hx ho
  obtain ⟨a,⟨t',ht',q,hq,hl,ha⟩,he⟩ := ho
  obtain rfl := mem_singleton.mp ht'
  exact h.1.free x hx ⟨a,⟨_,ht,q,hq,hl.trans_le hd,ha⟩,he⟩

theorem fringe_iff {A : Type} [LinearOrder A] [Fintype A] {R : Row A}
    {k : ℕ} {x : A} {S : Finset A} :
    x ∈ R.fringe k S ↔ x ∈ S ∧ ∃ y, y ∉ S ∧ R.cell k x = R.cell k y :=
  mem_filter

theorem LocalAgreement.end_of_gap (h : T.LocalAgreement y d P t i x)
    (hp : t ∈ P) (hi : x ∉ (T.mesh y).boundaries i)
    (hc : T.chosen y e Q i g) (ht : t ∈ Q) (hd : d ≤ e) (hx : x ∈ g)
    (hm : (T.selection y d P).marked i x)
    (hk : ∃ w ∈ g, ¬ (T.selection y d P).marked i w) :
    x ∈ T.longEnds y d t i := by
  classical
  obtain ⟨w,hw,hk⟩ := hk
  obtain ⟨s,hs,hsub⟩ := (T.region y d {t}).find_gap _ hc.1.nonempty hc.1.convex
    (chosen_free_before hc ht hd)
  have hlo := hc.2.1.1.trans (Demand.width_mono (fun x => ((T.mesh y).mass_pos x).le) hsub)
  have hl : Scales.upper (base D) i.val < Demand.width (T.mesh y).mass s := by
    by_contra! hle
    exact hk (Or.inr ⟨s,h.short hp hi hs (hsub hx) hlo hle,w,hsub hw,rfl⟩)
  refine mem_biUnion.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,hs,hl⟩,?_⟩
  rw [fringe_iff]
  refine ⟨hsub hx,?_⟩
  rcases hm with ⟨z,hz,he⟩ | ⟨s',hg,z,hz,he⟩
  · have eq : (T.mesh y).index (i.val+1) x = (T.mesh y).index (i.val+1) z := he
    have near : z ∈ (T.mesh y).near x.val (2*(T.mesh y).radius i) := by
      have := (T.mesh y).cell_close eq
      have := (T.mesh y).cell_close eq.symm
      have := (T.mesh y).radius_current i
      exact (T.mesh y).mem_near.mpr (by omega)
    exact ⟨z,fun hz' => hs.free z hz' (h.slot near ⟨z,hz,rfl⟩),he⟩
  · refine ⟨z,?_,he⟩
    intro hzs
    have h₁ := chosen_contains hg hp hs ⟨z,hzs,hz⟩
    exact hk (Or.inr ⟨s',hg,w,h₁ (hsub hw),rfl⟩)

end DSA.Parameters.Trial
