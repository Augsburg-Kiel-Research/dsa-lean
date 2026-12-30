/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Line

@[expose] public section

/-!
# Children forced by a successful interval test

Each successful interval supplies three distinct surviving children.
The first and last stay within less than one unit of the boundaries.
A block is never identified by the nominal parent IDs of its children.
-/

namespace DSA.Hardness.Spacing.Phase
open Finset Division
open Division.Kind
variable {H a w l u x r b t : ℕ} (p : Phase H a w)

def outer := p.rows first ∪ p.rows second

structure Block (l u r b t : ℕ) : Prop where
  low : l ≤ r
  high : t+7*a ≤ u
  width : u < l+22*a
  order₁ : r+7*a ≤ b
  order₂ : b+7*a ≤ t
  left : r ∈ p.outer
  middle : b ∈ p.rows last
  right : t ∈ p.outer

variable {p}

theorem Window.block (g : p.Window l u x)
    (success : ∀ j, (Ico l u \ p.occ j).card < a) :
    ∃ r b t, p.Block l u r b t := by
  have fit := g.fits
  have hs := g.small success
  obtain ⟨σ,hsig,he⟩ := fit.width hs
  obtain ⟨_,_,_,r,_,t,_,b,_,_,_,hr,_,ht,_,hb,order⟩ := ordered fit hs
  have hr' : r ∈ p.localRows l u first := by simp [hr]
  have ht' : t ∈ p.localRows l u second := by simp [ht]
  have hb' : b ∈ p.localRows l u last := by simp [hb]
  have er : r ∈ p.outer := mem_union_left _ (mem_filter.mp hr').1
  have et : t ∈ p.outer := mem_union_right _ (mem_filter.mp ht').1
  have eb : b ∈ p.rows last := (mem_filter.mp hb').1
  have br : l ≤ r ∧ r+7*a ≤ u := fit.bounds hr'
  have bt : l ≤ t ∧ t+7*a ≤ u := fit.bounds ht'
  rcases order with f | f
  · rcases f with ⟨_,_,_,_,_,h₁,h₂⟩
    exact ⟨r,b,t,br.1,bt.2,by omega,h₁,h₂,er,eb,et⟩
  · rcases f with ⟨_,_,_,_,_,h₁,h₂⟩
    exact ⟨t,b,r,bt.1,br.2,by omega,h₁,h₂,et,eb,er⟩

namespace Block

theorem gaps (c : p.Block l u r b t) :
    r < l+a ∧ b < r+8*a ∧ t < b+8*a ∧ u < t+8*a := by
  have := c.low
  have := c.high
  have := c.order₁
  have := c.order₂
  have := c.width
  omega

theorem next (c : p.Block l u r b t) {s : Line H (7*a)}
    (hr : r ∈ s.all) (hb : b ∈ s.all) (ht : t ∈ s.all) :
    s.Next r b ∧ s.Next b t := by
  have := c.gaps
  exact ⟨Line.tight hr hb c.order₁ (by omega),Line.tight hb ht c.order₂ (by omega)⟩

theorem inside (c : p.Block l u r b t) {z : ℕ} (hz : z ∈ ({r,b,t} : Finset ℕ)) :
    l ≤ z ∧ z+7*a ≤ u := by
  have := c.low
  have := c.high
  have := c.order₁
  have := c.order₂
  simp only [mem_insert, mem_singleton] at hz
  omega

theorem disjoint {l' u' r' b' t' : ℕ}
    (c : p.Block l u r b t) (c' : p.Block l' u' r' b' t') (h : u ≤ l' ∨ u' ≤ l) :
    Disjoint ({r,b,t} : Finset ℕ) {r',b',t'} := by
  refine disjoint_left.mpr ?_
  intro z hz hz'
  have := c.inside hz
  have := c'.inside hz'
  have := p.pos
  omega

end Block
end DSA.Hardness.Spacing.Phase
