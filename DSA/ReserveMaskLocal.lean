/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveWindows

/-!
# Locality of the actual masks

Suppose all fine cell indicators agree between two periods near an atom.
A selected gap touching the atom's current cell, including both its complete
neighbors, lies in this neighborhood. Its guards therefore persist, and
its selection is unaffected. No parent boundary is discarded in this step.
-/

@[expose] public section

namespace DSA.Reserve.Mesh

open Parameters

theorem radius_margin {D : ℕ} (M : Mesh D) (i : Fin D) :
    M.block (i.val+1) + 2 * M.block (i.val+2) ≤ M.radius i := by
  have hp := Address.base_pos M.large
  have hs : (1 : ℚ) ≤ base D := by exact_mod_cast (show 1 ≤ base D from hp)
  have hw := Scales.w_pos hp (i.val+1)
  have hu : 2 * Scales.w (base D) (i.val+1) ≤ Scales.upper (base D) i.val := by
    rw [Scales.upper,Scales.band]
    exact (mul_le_mul_of_nonneg_right (by linarith : (2:ℚ) ≤ 2*base D) hw.le).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hs))
  have h := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℚ) M.n)
  rw [mul_assoc,M.scale (by omega),M.radius_eq] at h
  have hc : 2 * M.block (i.val+1) ≤ M.radius i := by exact_mod_cast h
  have hf : 4 * M.block (i.val+2) ≤ M.radius i :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp))
  omega

end DSA.Reserve.Mesh

namespace DSA.Parameters.Trial

open Finset Reserve Time

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {y : ι → ℚ} {d : ℕ} {P Q : Finset ℚ} {i : Fin D}
    {x z l r : T.Atom y} {g : Finset (T.Atom y)}

theorem Neighbors.near (h : T.Neighbors y d P i g l r)
    (hu : Demand.width (T.mesh y).mass g ≤ Scales.upper (base D) i.val)
    (hz : z ∈ g) (he : (T.mesh y).index (i.val+1) x = (T.mesh y).index (i.val+1) z) :
    g ∪ T.adjacent y i l ∪ T.adjacent y i r ⊆
      (T.mesh y).near x.val (2*(T.mesh y).radius i) := by
  let M := T.mesh y
  let s := g ∪ T.adjacent y i l ∪ T.adjacent y i r
  have hf (w) : (T.adjacent y i w).card = M.block (i.val+2) :=
    M.fiber_card (by omega) _
  have hs : s.card ≤ g.card + M.block (i.val+2) + M.block (i.val+2) := by
    apply (card_union_le _ _).trans
    rw [hf]
    apply Nat.add_le_add_right
    apply (card_union_le _ _).trans
    rw [hf]
  intro a ha
  have hz' : z ∈ s := mem_union_left _ (mem_union_left _ hz)
  have h₁ := M.interval_count h.convex hz' ha
  have h₂ := M.interval_count h.convex ha hz'
  have h₃ := M.cell_close he
  have h₄ := M.cell_close he.symm
  have h₅ := M.gap_card hu
  have h₆ := M.radius_margin i
  apply M.mem_near.mpr
  unfold s M at *
  omega

theorem Neighbors.maximal (h : T.Neighbors y d P i g l r)
    (hne : P.Nonempty) (s : Finset (T.Atom y)) (hc : interval s)
    (hf : (T.region y d P).free (i.val+2) s) (hm : ∃ w ∈ g, w ∈ s) : s ⊆ g := by
  obtain ⟨t,ht⟩ := hne
  obtain ⟨w,hw,hw'⟩ := hm
  have avoid (a : T.Atom y) (ha : a ∈ s) : ¬T.previous y d t a :=
    fun hp => hf a ha ⟨a,⟨t,ht,hp⟩,rfl⟩
  have miss (u : T.Atom y) (hu : ∃ b ∈ T.adjacent y i u, T.previous y d t b)
      (a : T.Atom y) (ha : a ∈ s) : a ∉ T.adjacent y i u := by
    obtain ⟨b,hb,hp⟩ := hu
    intro he
    exact hf a ha ⟨b,⟨t,ht,hp⟩,
      ((T.mesh y).mem_fiber.mp he).trans ((T.mesh y).mem_fiber.mp hb).symm⟩
  intro a ha
  have hs := (h.guards ht).inside hc ⟨w,hw',hw⟩ avoid ha
  exact (mem_union.mp ((mem_union.mp hs).resolve_right (miss r (h.live_right _ ht) a ha))).resolve_right
    (miss l (h.live_left _ ht) a ha)

def MaskAgreement (T : Trial X D H) (y : ι → ℚ) (d : ℕ) (P Q : Finset ℚ)
    (i : Fin D) (x : T.Atom y) :=
  ∀ a ∈ (T.mesh y).near x.val (2*(T.mesh y).radius i), ∀ s ∈ P, ∀ t ∈ Q,
    (T.region y d {s}).occupied (i.val+2) a ↔ (T.region y d {t}).occupied (i.val+2) a

namespace MaskAgreement

variable (h : T.MaskAgreement y d P Q i x)

include h in
theorem symm : T.MaskAgreement y d Q P i x :=
  fun a ha t ht s hs => (h a ha s hs t ht).symm

include h in
theorem chosen (hq : Q.Nonempty) (hc : T.chosen y d P i g)
    (hz : z ∈ g) (he : (T.mesh y).index (i.val+1) x = (T.mesh y).index (i.val+1) z) :
    T.chosen y d Q i g := by
  obtain ⟨hg,hu,⟨s,hs⟩,l,r,hn⟩ := hc
  have ha := hn.near hu.2 hz he
  have live (w : T.Atom y) (hw : T.adjacent y i w ⊆ g ∪ T.adjacent y i l ∪ T.adjacent y i r)
      (hl : ∃ a ∈ T.adjacent y i w, T.previous y d s a) (t : ℚ) (ht : t ∈ Q) :
      ∃ a ∈ T.adjacent y i w, T.previous y d t a := by
    obtain ⟨a,h₁,h₂⟩ := hl
    have ho := (h a (ha (hw h₁)) s hs t ht).mp ⟨a,⟨_,mem_singleton_self _,h₂⟩,rfl⟩
    obtain ⟨b,⟨v,hv,hp⟩,hb⟩ := ho
    obtain rfl := mem_singleton.mp hv
    exact ⟨b,(T.mesh y).mem_fiber.mpr (hb.symm.trans ((T.mesh y).mem_fiber.mp h₁)),hp⟩
  have hnew : T.Neighbors y d Q i g l r :=
    ⟨hn.convex,hn.left,hn.right,hn.parent,
      live l (fun _ hm => mem_union_left _ (mem_union_right _ hm)) (hn.live_left _ hs),
      live r (fun _ hm => mem_union_right _ hm) (hn.live_right _ hs)⟩
  refine ⟨⟨hg.nonempty,hg.convex,?_,hnew.maximal hq⟩,hu,hq,l,r,hnew⟩
  rintro a hm ⟨b,⟨t,ht,hp⟩,he⟩
  apply hg.free _ hm
  apply period_occupied hs
  exact (h a (ha (mem_union_left _ (mem_union_left _ hm))) s hs t ht).mpr
    ⟨b,⟨_,mem_singleton_self _,hp⟩,he⟩

include h in
theorem marked (hq : Q.Nonempty) (hm : (T.selection y d P).marked i x) :
    (T.selection y d Q).marked i x := by
  rcases hm with ⟨a,⟨s,hs,hp⟩,he⟩ | ⟨g,hg,z,hz,he⟩
  · have eq : (T.mesh y).index (i.val+1) x = (T.mesh y).index (i.val+1) a := he
    have hn : a ∈ (T.mesh y).near x.val (2*(T.mesh y).radius i) := by
      have := (T.mesh y).cell_close eq
      have := (T.mesh y).cell_close eq.symm
      have := (T.mesh y).radius_current i
      exact (T.mesh y).mem_near.mpr (by omega)
    obtain ⟨t,ht⟩ := hq
    have ho := (h a hn s hs t ht).mp ⟨a,⟨_,mem_singleton_self _,hp⟩,rfl⟩
    exact Or.inl ((T.region y d Q).occupied_whole he
      ((T.region y d Q).occupied_coarse (by omega) (period_occupied ht ho)))
  · exact Or.inr ⟨g,h.chosen hq hg hz he,z,hz,he⟩

end MaskAgreement

theorem cutoff_eq (hp : P.Nonempty) (hq : Q.Nonempty)
    (h : ∀ i, T.MaskAgreement y d P Q i x) :
    (T.selection y d P).mask.cutoff x = (T.selection y d Q).mask.cutoff x := by
  unfold Mask.cutoff
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and,Selection.covered]
  exact ⟨(h i).marked hq,(h i).symm.marked hp⟩

end DSA.Parameters.Trial
