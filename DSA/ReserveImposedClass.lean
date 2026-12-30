/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveImposedCore

/-!
# Classification of imposed requests

Work at one atom of the envelope core outside all exceptional sets.
The newly frozen cell has the same parent as this atom. If the short
current gap is not used then the atom had already been marked there at
an earlier step. A short gap at that step would have marked the newly
frozen cell too, contradicting availability before the current step.
-/

@[expose] public section

namespace DSA.Parameters.Trial

open Finset Reserve Time

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H) (y : ι → ℚ) (t : ℚ) (i : Fin D)

noncomputable def uncertain :=
  (range (stages D)).biUnion fun d => T.changes y d t i ∪ (T.mesh y).boundaries i

theorem uncertain_width :
    Demand.width (T.mesh y).mass (T.uncertain y t i) ≤
      (stages D : ℚ) * ((1+32*(base D : ℚ)^56) * (1/(base D : ℚ)^120) + 8/(base D : ℚ)^42) := by
  have hw (x) := ((T.mesh y).mass_pos x).le
  apply (Demand.width_union hw _ _).trans
  apply (sum_le_sum (s := range (stages D)) fun d _ =>
    (Demand.union_bound hw _ _).trans
      (add_le_add (T.changes_width y d t i) ((T.mesh y).boundaries_width i))).trans
  rw [sum_const,card_range,nsmul_eq_mul]

def reachesEnd (q : Ranked ι) : Prop :=
  ∃ (d : Fin (stages D)) (g : Finset (T.Atom y)), g ∈ T.longGaps y d.val t i ∧
    (T.region y d.val {t}).touches (i.val+1) (T.strip y q.label) g

variable {T y t i} {z : Coins ι D} {q : Ranked ι} {d : ℕ}
    {x w : T.Atom y} {P : Finset ℚ} {u : Fin (Draw.samples D)}

theorem ImposedAt.long_end (hb : T.ImposedAt y z t q i) (h : T.Witness y)
    (hd : d < stages D) (hw : w ∈ T.wholePart y i q)
    (ha : T.LocalAgreement y d P t i w) (ht : t ∈ P)
    (hx : x ∈ T.strip y q.label) (hm : (T.selection y d P).marked i x)
    {g : Finset (T.Atom y)} (hg : (T.region y d {t}).Gap (i.val+2) g)
    (hs : T.wholePart y i q ⊆ g)
    (hl : Scales.upper (base D) i.val < Demand.width (T.mesh y).mass g) :
    T.reachesEnd y t i q := by
  classical
  have hw' := T.whole_subset y i q hw
  refine ⟨⟨d,hd⟩,g,mem_filter.mpr ⟨mem_univ _,hg,hl⟩,?_⟩
  by_cases hxg : x ∈ g
  · apply (T.region y d {t}).touches_fringe _ hg.convex hx
    apply fringe_iff.mpr
    refine ⟨hxg,?_⟩
    rcases hm with ⟨b,hprev,he⟩ | ⟨s,hc,b,hbs,he⟩
    · have eq : (T.mesh y).index (i.val+1) x = (T.mesh y).index (i.val+1) b := he
      have hn : b ∈ (T.mesh y).near w.val (2*(T.mesh y).radius i) := by
        have := (T.mesh y).cell_close eq
        have := (T.mesh y).cell_close eq.symm
        have := (T.mesh y).radius_current i
        have := hb.close h hx hw'
        have := hb.close h hw' hx
        exact (T.mesh y).mem_near.mpr (by omega)
      exact ⟨b,fun hbg => hg.free b hbg (ha.slot hn ⟨b,hprev,rfl⟩),he⟩
    · refine ⟨b,?_,he⟩
      intro hbg
      have hsub := chosen_contains hc ht hg ⟨b,hbg,hbs⟩
      have hw := Demand.width_mono (fun x => ((T.mesh y).mass_pos x).le) hsub
      exact hl.not_ge (hw.trans ((T.selection y d P).limits _ _ hc).2)
  · exact (T.region y d {t}).touches_outside _ hg.convex (T.strip_interval y _) hx hxg hw' (hs hw)

/-- If no long end is touched, every stopping mask at an earlier depth
which marks a point of the envelope must have selected the gap containing
the entire core. -/
theorem ImposedAt.short_gap (hb : T.ImposedAt y z t q i) (h : T.Witness y)
    (hq : q ∈ T.rankedAt T.root t) (hd : d ≤ q.depth)
    (hw : w ∈ T.wholePart y i q) (hr : w ∉ T.uncertain y t i)
    (hx : x ∈ T.strip y q.label) (hm : (T.selection y d P).marked i x)
    (hs : T.schedule y z d t ((T.mesh y).rowId w) = some (P,u))
    (hne : ¬T.reachesEnd y t i q) :
    ∃ g, T.chosen y d P i g ∧ (T.region y d {t}).Gap (i.val+2) g ∧
      T.wholePart y i q ⊆ g := by
  have hd' := hd.trans_lt (ranked_valid hq).1.1
  have ht : t ∈ P := (T.frame y z d t).covers _ (T.in_copy _ _) _ _ _ hs
  have hno : w ∉ T.changes y d t i ∪ (T.mesh y).boundaries i :=
    fun h => hr (mem_biUnion.mpr ⟨d,mem_range.mpr hd',h⟩)
  have ha := schedule_agreement hs (fun h => hno (mem_union_left _ h))
  obtain ⟨g,hg,hsub,hl⟩ := hb.free_gap h hq hd
  refine ⟨g,ha.short ht (fun h => hno (mem_union_right _ h)) hg (hsub hw) hl ?_,hg,hsub⟩
  exact le_of_not_gt fun hlong => hne (hb.long_end h hd' hw ha ht hx hm hg hsub hlong)

theorem ImposedAt.classification (hb : T.ImposedAt y z t q i) (h : T.Witness y)
    (hq : q ∈ h.remaining z t) :
    T.wholePart y i q ⊆ T.uncertain y t i ∨ T.reachesEnd y t i q := by
  classical
  by_cases hne : T.reachesEnd y t i q
  · exact Or.inr hne
  left
  intro w hw
  by_contra hr
  have ha := remaining_active hq
  have hw' := T.whole_subset y i q hw
  obtain ⟨x,hx,hxi,hxf⟩ := hb.2.2
  obtain ⟨d,hd,P,u,hs,hm,hlo,hi⟩ := first_freeze hxi hxf
  have hd' := Nat.le_of_lt_succ hd
  have hp := hd'.trans_lt (ranked_valid ha).1.1
  have hparent : (T.mesh y).index i.val x = (T.mesh y).index i.val w := by
    apply (T.mesh y).interior_parent (i := i)
    · exact fun h => hr (mem_biUnion.mpr ⟨d,mem_range.mpr hp,mem_union_right _ h⟩)
    · have h₁ := hb.close h hx hw'
      have h₂ := hb.close h hw' hx
      exact (T.mesh y).mem_near.mpr (by omega)
  have he := (T.mesh y).same_row hparent
  rw [he] at hs
  obtain ⟨g,hg,_,hgsub⟩ := hb.short_gap h ha hd' hw hr hx hm hs hne
  rcases le_or_gt ((T.gridState y z t d).value w).threshold i.val with hl | hhigh
  · have eq : (T.gridState y z t d).value w = (T.gridState y z t d).value x := by
      have hh := ((T.gridState y z t d).coherent ((T.mesh y).rowId w))
      have hc : (T.mesh y).grid.common i w x :=
        fun _ hlt => (T.mesh y).index_nested (Fin.lt_def.mp hlt) hparent.symm
      rw [Mesh.State.value,he] at hlo
      rw [Mesh.State.value,Mesh.State.value,he]
      exact hh.sync i w x hc hl hlo
    exact remaining_not_used hq hd' hs hg (hgsub hw) hw' hl ((congrArg Status.index eq).trans hi)
  obtain ⟨k,hk,Q,v,hstop,hmark⟩ := (T.threshold_raised y z t d w i).mp hhigh
  obtain ⟨s,hc,hg',hsub⟩ :=
    hb.short_gap h ha (hk.le.trans hd') hw hr hw' hmark hstop hne
  have hno : ¬ (T.selection y k Q).marked i x := by
    intro hmx
    rw [← he] at hstop
    exact hlo.not_gt ((T.threshold_raised y z t d x i).mpr ⟨k,hk,Q,v,hstop,hmx⟩)
  have ht : t ∈ Q := (T.frame y z k t).covers _ (T.in_copy _ _) _ _ _ hstop
  have hf : ¬(T.region y k {t}).occupied (i.val+2) x :=
    fun hocc => hno (Or.inl ((T.region y k Q).occupied_coarse (Nat.le_succ _)
      (period_occupied ht hocc)))
  have hxs := (T.region y k {t}).connected (i.val+2) (T.strip_interval y _) hx
    ⟨w,hw⟩ hg' hsub hf
  exact hno (Or.inr ⟨s,hc,x,hxs,rfl⟩)

end DSA.Parameters.Trial
