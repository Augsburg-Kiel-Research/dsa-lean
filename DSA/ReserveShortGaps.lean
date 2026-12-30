/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveBrackets

/-!
# Selection of short gaps away from changing cells

Use the maximal gap at one particular slot of the old copy. The same
gap is selected for the entire old period if the fine cells near the
point agree and the parent boundaries are sufficiently far away.
-/

@[expose] public section

namespace DSA.Parameters.Trial

open Finset Reserve Time

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H) (y : ι → ℚ) (d : ℕ) (P : Finset ℚ) (t : ℚ)
    (i : Fin D) (x : T.Atom y)

def LocalAgreement : Prop :=
  ∀ r ∈ (T.mesh y).near x.val (2*(T.mesh y).radius i), ∀ s ∈ P,
    (T.region y d {s}).occupied (i.val+2) r ↔ (T.region y d {t}).occupied (i.val+2) r

variable {T y d P t i x} {g : Finset (T.Atom y)}

theorem period_occupied (ht : t ∈ P) {j : ℕ}
    (h : (T.region y d {t}).occupied j x) : (T.region y d P).occupied j x := by
  obtain ⟨a,⟨b,hb,hp⟩,he⟩ := h
  obtain rfl := mem_singleton.mp hb
  exact ⟨a,⟨_,ht,hp⟩,he⟩

theorem LocalAgreement.slot (h : T.LocalAgreement y d P t i x)
    {r : T.Atom y} (hr : r ∈ (T.mesh y).near x.val (2*(T.mesh y).radius i))
    (ho : (T.region y d P).occupied (i.val+2) r) :
    (T.region y d {t}).occupied (i.val+2) r := by
  obtain ⟨z,⟨s,hs,hp⟩,he⟩ := ho
  exact (h r hr s hs).mp ⟨z,⟨s,mem_singleton_self _,hp⟩,he⟩

theorem LocalAgreement.guard (h : T.LocalAgreement y d P t i x)
    {r : T.Atom y} (hr : r ∈ (T.mesh y).near x.val (2*(T.mesh y).radius i))
    (ho : (T.region y d {t}).occupied (i.val+2) r) :
    ∀ s ∈ P, ∃ a ∈ T.adjacent y i r, T.previous y d s a := by
  intro s hs
  obtain ⟨a,⟨b,hb,hp⟩,he⟩ := (h r hr s hs).mpr ho
  obtain rfl := mem_singleton.mp hb
  exact ⟨a,(T.mesh y).mem_fiber.mpr he.symm,hp⟩

theorem LocalAgreement.short (h : T.LocalAgreement y d P t i x) (ht : t ∈ P)
    (hi : x ∉ (T.mesh y).boundaries i) (hg : (T.region y d {t}).Gap (i.val+2) g)
    (hx : x ∈ g)
    (hl : Scales.lower (base D) i.val ≤ Demand.width (T.mesh y).mass g)
    (hu : Demand.width (T.mesh y).mass g ≤ Scales.upper (base D) i.val) :
    T.chosen y d P i g := by
  let M := T.mesh y
  have hc := M.gap_card hu
  obtain ⟨l,r,hb,h₁,h₂⟩ := Mesh.bracket_exists hg.convex hc hx hi
  obtain ⟨h₃,h₄⟩ := hb.occupied hg
  change x.val ≤ l.val + M.radius i at h₁
  change r.val ≤ x.val + M.radius i at h₂
  have h₅ := Fin.lt_def.mp (hb.left _ hx)
  have h₆ := Fin.lt_def.mp (hb.right _ hx)
  have hs (z : T.Atom y) (hz : z ∈ g) : z ∈ M.near x.val (2*M.radius i) := by
    have := M.interval_count hg.convex hx hz
    have := M.interval_count hg.convex hz hx
    apply M.mem_near.mpr
    omega
  have hside (w : T.Atom y) (hw₁ : x.val ≤ w.val + M.radius i)
      (hw₂ : w.val ≤ x.val + M.radius i) (z : T.Atom y) (hz : z ∈ T.adjacent y i w) :
      z ∈ M.near x.val (2*M.radius i) := by
    have he := M.mem_fiber.mp hz
    have := M.cell_close he
    have := M.cell_close he.symm
    have := M.radius_fine i
    apply M.mem_near.mpr
    omega
  have hn : l ∈ M.near x.val (2*M.radius i) := M.mem_near.mpr (by omega)
  have hn' : r ∈ M.near x.val (2*M.radius i) := M.mem_near.mpr (by omega)
  refine ⟨⟨hg.nonempty,hg.convex,?_,?_⟩,⟨hl,hu⟩,⟨t,ht⟩,l,r,
    hb.span _ hg.nonempty,?_,?_,?_,h.guard hn h₃,h.guard hn' h₄⟩
  · intro z hz ho
    exact hg.free z hz (h.slot (hs z hz) ho)
  · intro s hconv hf hne
    exact hg.maximal s hconv (fun a ha ho => hf a ha (period_occupied ht ho)) hne
  · intro z hz w hw
    have he := M.mem_fiber.mp hz
    by_contra! hle
    have hm := le_antisymm ((M.index_mono _ hle).trans_eq he)
      (M.index_mono _ (hb.left _ hw).le)
    exact hg.free w hw ((T.region y d {t}).occupied_whole hm h₃)
  · intro z hz w hw
    have he := M.mem_fiber.mp hz
    by_contra! hle
    have hm := le_antisymm (M.index_mono _ (hb.right _ hw).le)
      (he.ge.trans (M.index_mono _ hle))
    exact hg.free w hw ((T.region y d {t}).occupied_whole hm h₄)
  · intro z hz
    apply Eq.trans _ (M.interior_parent hi hn).symm
    apply M.interior_parent hi
    rcases mem_union.mp hz with hz | hz
    · rcases mem_union.mp hz with hz | hz
      · exact hs z hz
      · exact hside l h₁ (by omega) z hz
    · exact hside r (by omega) h₂ z hz

end DSA.Parameters.Trial
