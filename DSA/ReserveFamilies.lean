/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveOpenSpace

/-!
# Grouping actual transfers by their gap

The active set is the ranked family of the trial at the chosen slot.
A Boolean flag skips requests which have already been assigned. Every
remaining request at this rank or below which meets a used gap is
charged to exactly one such gap. The charge is its rounded height.
-/

@[expose] public section

namespace DSA.Parameters.Trial

open Finset Reserve Time

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H) (y : ι → ℚ) (d : ℕ) (σ : Stops D) (a : T.State y)

noncomputable def usedSet (u : Fin D) (v : Option (Fin D)) : Finset (T.Hole y) := by
  classical
  exact univ.filter fun b => successor b.1 = v ∧ T.used y d σ a u b.1 b.2

noncomputable def transfersAt (keep : Ranked ι → Bool) (t : ℚ) (u : Fin D) (b : T.Hole y) :
    Finset (Ranked ι) := by
  classical
  exact (T.rankedAt T.root t).filter fun q =>
    d ≤ q.depth ∧ keep q ∧ T.claim y d σ a q = some (u,b)

def guardedBy (t : ℚ) (b : T.Hole y) (p : Finset (T.Atom y) × Finset (T.Atom y)) : Prop :=
  Demand.Guarded b.2 p.1 p.2 (T.previous y d t) ∧
  Demand.width (T.mesh y).mass p.1 = Scales.w (base D) (b.1.val+2) ∧
  Demand.width (T.mesh y).mass p.2 = Scales.w (base D) (b.1.val+2)

noncomputable def sides (t : ℚ) (b : T.Hole y) :=
  (pick (T.guardedBy y d t b)).getD (∅,∅)

variable {T y d σ a} {t : ℚ} {u : Fin D} {v : Option (Fin D)}
    {b : T.Hole y} {q : Ranked ι} {keep : Ranked ι → Bool}

theorem mem_usedSet : b ∈ T.usedSet y d σ a u v ↔
    successor b.1 = v ∧ T.used y d σ a u b.1 b.2 := by
  classical
  simp [usedSet]

theorem mem_transfersAt : q ∈ T.transfersAt y d σ a keep t u b ↔
    q ∈ T.rankedAt T.root t ∧ d ≤ q.depth ∧ keep q ∧ T.claim y d σ a q = some (u,b) := by
  classical
  exact mem_filter

theorem charges_once (h : q ∈ T.transfersAt y d σ a keep t u b)
    {u' : Fin D} {b' : T.Hole y} (h' : q ∈ T.transfersAt y d σ a keep t u' b') :
    u = u' ∧ b = b' :=
  Prod.mk.inj (Option.some.inj ((mem_transfersAt.mp h).2.2.2.symm.trans
    (mem_transfersAt.mp h').2.2.2))

theorem charges_touch (hq : q ∈ T.rankedAt T.root t) (hd : d ≤ q.depth) (hk : keep q)
    (hu : T.used y d σ a u b.1 b.2) (hx : ∃ x ∈ T.strip y q.label, x ∈ b.2) :
    ∃ (u' : Fin D) (b' : T.Hole y), b' ∈ T.usedSet y d σ a u' (successor b'.1) ∧
      q ∈ T.transfersAt y d σ a keep t u' b' := by
  cases he : T.claim y d σ a q with
  | none => exact (missed he (u,b) ⟨hu,hx⟩).elim
  | some p =>
    obtain ⟨i,g⟩ := p
    exact ⟨i,g,mem_usedSet.mpr ⟨rfl,(picked he).1⟩,mem_transfersAt.mpr ⟨hq,hd,hk,he⟩⟩

theorem guards_exist (ht : σ.covers t) (hb : b ∈ T.usedSet y d σ a u v) :
    T.guardedBy y d t b (T.sides y d t b) := by
  obtain ⟨P,hc,hmem⟩ := used_covered (mem_usedSet.mp hb).2 ht
  obtain ⟨_,_,_,l,r,h⟩ := hc
  unfold sides
  cases he : pick (T.guardedBy y d t b) with
  | none =>
    exact (missed he (T.adjacent y b.1 l,T.adjacent y b.1 r)
      ⟨h.guards hmem,T.adjacent_width y b.1 l,T.adjacent_width y b.1 r⟩).elim
  | some p => exact picked he

theorem gap_disjoint (T : Trial X D H) (y : ι → ℚ) (d : ℕ) (σ : Stops D) (a : T.State y)
    (u : Fin D) (v : Option (Fin D)) :
    Set.PairwiseDisjoint (↑(T.usedSet y d σ a u v)) (fun b : T.Hole y => b.2) := by
  intro b hb b' hb' hne
  obtain ⟨he,h⟩ := mem_usedSet.mp hb
  obtain ⟨he',h'⟩ := mem_usedSet.mp hb'
  apply disjoint_left.mpr
  intro x hx hx'
  have eq := he.trans he'.symm
  exact hne (Prod.ext (successor_injective eq) (used_disjoint h h' eq hx hx'))

noncomputable def Witness.family (hw : T.Witness y) (ht : σ.covers t) (d : ℕ)
    (a : T.State y) (keep : Ranked ι → Bool) (u : Fin D) (v : Option (Fin D)) :
    Demand.Family (T.Atom y) ℚ (Ranked ι) (T.Hole y) (T.mesh y).mass where
  gaps := T.usedSet y d σ a u v
  gap := Prod.snd
  left b := (T.sides y d t b).1
  right b := (T.sides y d t b).2
  useful b := T.useful y a b.1 b.2
  earlier := T.previous y d t
  jobs := T.transfersAt y d σ a keep t u
  env q := T.strip y q.label
  height q := T.rounded.height q.label
  guarded _ hb := (guards_exist ht hb).1
  useful_sub _ _ := filter_subset _ _
  disjoint := T.gap_disjoint y d σ a u v
  convex _ _ q _ := T.strip_interval y q.label
  touch _ _ _ hq := (picked (mem_transfersAt.mp hq).2.2.2).2
  avoid _ _ _ hq _ hx :=
    hw.avoids_previous (mem_transfersAt.mp hq).1 (mem_transfersAt.mp hq).2.1 hx
  separate _ _ _ hq _ hr hne :=
    hw.ranked_apart (mem_transfersAt.mp hq).1 (mem_transfersAt.mp hr).1 hne
  fits _ _ q _ := hw.size_le q.label

theorem family_sizes (ht : σ.covers t) (hb : b ∈ T.usedSet y d σ a u v) :
    u ≤ b.1 ∧ successor b.1 = v ∧
    Scales.lower (base D) b.1.val ≤ Demand.width (T.mesh y).mass b.2 ∧
    Demand.width (T.mesh y).mass b.2 ≤ Scales.upper (base D) b.1.val ∧
    Demand.width (T.mesh y).mass (T.sides y d t b).1 ≤ Scales.w (base D) (b.1.val+2) ∧
    Demand.width (T.mesh y).mass (T.sides y d t b).2 ≤ Scales.w (base D) (b.1.val+2) := by
  obtain ⟨he,h⟩ := mem_usedSet.mp hb
  obtain ⟨_,_,_,_,_,hc,_,hle,_⟩ := h
  obtain ⟨_,hl,hr⟩ := guards_exist ht hb
  exact ⟨hle,he,hc.2.1.1,hc.2.1.2,hl.le,hr.le⟩

end DSA.Parameters.Trial
