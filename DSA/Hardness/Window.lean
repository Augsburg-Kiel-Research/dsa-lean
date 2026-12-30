/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Division

@[expose] public section

/-!
# Restricting one division phase to a gap

The other color supplies a set of fixed barriers. In the first phase
these are parents. In the second they are surviving children. The width
of a barrier is therefore a parameter. A phase need not assign any of
its new requests to a specific parent.
-/

namespace DSA.Hardness.Spacing
open Finset Division
open Division.Kind

structure Phase (H a w : ℕ) where
  rows : Positions
  walls : Finset ℕ
  occ : Fin 5 → Finset ℕ
  pos : 0 < a
  thick : 0 < w
  top : ∀ k, ∀ x ∈ rows k, x + size k * a ≤ H
  clear : ∀ k, ∀ x ∈ rows k, ∀ y ∈ walls, Separate x (size k*a) y w
  apart : ∀ j, ∀ k ∈ live j, ∀ m ∈ live j, ∀ x ∈ rows k, ∀ y ∈ rows m,
    k ≠ m ∨ x ≠ y → Separate x (size k*a) y (size m*a)
  cover : ∀ j, occ j ⊆ busy rows a j ∪ walls.biUnion (fun x => Ico x (x+w))

variable {H a w l u x : ℕ} (p : Phase H a w)

namespace Phase

def localRows (l u : ℕ) : Positions :=
  fun k => (p.rows k).filter (fun x => l ≤ x ∧ x < u)

/-- At the start of this phase, the gap contains precisely one
parent. Its sides are either fixed requests or the strip boundaries. -/
structure Window (l u x : ℕ) : Prop where
  top : u ≤ H
  left : l = 0 ∨ ∃ y ∈ p.walls, y+w = l
  right : u = H ∨ u ∈ p.walls
  clear : ∀ y ∈ p.walls, y+w ≤ l ∨ u ≤ y
  single : p.localRows l u parent = {x}

variable {p}

namespace Window

theorem bounds (g : p.Window l u x) {k : Kind} {r : ℕ} (hr : r ∈ p.rows k) :
    r + size k*a ≤ l ∨ u ≤ r ∨ (l ≤ r ∧ r+size k*a ≤ u) := by
  have bot : r + size k*a ≤ l ∨ l ≤ r := by
    rcases g.left with hl | ⟨y,hy,he⟩
    · exact .inr (by omega)
    · rcases p.clear k r hr y hy with h | h <;> omega
  have high : u ≤ r ∨ r + size k*a ≤ u := by
    rcases g.right with hu | hu
    · exact .inr (hu.symm ▸ p.top k r hr)
    · rcases p.clear k r hr u hu with h | h <;> omega
  omega

theorem fits (g : p.Window l u x) : Fits (p.localRows l u) a l u := by
  refine ⟨p.pos, by rw [g.single, card_singleton], ?_, ?_⟩
  · intro k r hr t ht
    obtain ⟨hr',hl,hu⟩ := mem_filter.mp hr
    have := g.bounds hr'
    have := mem_Ico.mp ht
    exact mem_Ico.mpr (by omega)
  · intro j k hk m hm r hr s hs hne
    refine disjoint_left.mpr ?_
    intro t ht ht'
    have := mem_Ico.mp ht
    have := mem_Ico.mp ht'
    rcases p.apart j k hk m hm r (mem_filter.mp hr).1 s (mem_filter.mp hs).1 hne with h | h <;>
      omega

theorem inside (g : p.Window l u x) (j : Fin 5) :
    Ico l u ∩ p.occ j ⊆ busy (p.localRows l u) a j := by
  intro t ht
  obtain ⟨htl,htp⟩ := mem_inter.mp ht
  have := mem_Ico.mp htl
  rcases mem_union.mp (p.cover j htp) with h | h
  · obtain ⟨k,hk,h⟩ := mem_biUnion.mp h
    obtain ⟨r,hr,ht⟩ := mem_biUnion.mp h
    have := mem_Ico.mp ht
    have := g.bounds hr
    exact mem_biUnion.mpr ⟨k,hk,mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨hr,by omega⟩,ht⟩⟩
  · obtain ⟨y,hy,h⟩ := mem_biUnion.mp h
    have := mem_Ico.mp h
    have := g.clear y hy
    omega

theorem small (g : p.Window l u x) (success : ∀ j, (Ico l u \ p.occ j).card < a) :
    Small (p.localRows l u) a l u := by
  intro j
  refine lt_of_le_of_lt (card_le_card ?_) (success j)
  intro t ht
  obtain ⟨ht₁,ht₂⟩ := mem_sdiff.mp ht
  exact mem_sdiff.mpr ⟨ht₁,fun h => ht₂ (g.inside j (mem_inter.mpr ⟨ht₁,h⟩))⟩

theorem parent_inside (g : p.Window l u x) : l ≤ x ∧ x+21*a ≤ u :=
  g.fits.bounds (k := parent) (by rw [g.single]; exact mem_singleton_self x)

theorem disjoint {l' u' x' : ℕ} (g : p.Window l u x)
    (g' : p.Window l' u' x') (hne : x ≠ x') : u ≤ l' ∨ u' ≤ l := by
  by_contra! h
  have hp := p.pos
  have hw := p.thick
  have := g.parent_inside
  have := g'.parent_inside
  have hlo : l ≤ l' := by
    rcases g.left with he | ⟨y,hy,he⟩
    · omega
    · have := g'.clear _ hy
      omega
  have hhi : u' ≤ u := by
    rcases g.right with he | he
    · have := g'.top
      omega
    · have := g'.clear _ he
      omega
  have hx' : x' ∈ p.localRows l' u' parent := g'.single.symm ▸ mem_singleton_self _
  have hx : x' ∈ p.localRows l u parent :=
    mem_filter.mpr ⟨(mem_filter.mp hx').1,by omega⟩
  rw [g.single,mem_singleton] at hx
  exact hne hx.symm

end Window
end Phase
end DSA.Hardness.Spacing
