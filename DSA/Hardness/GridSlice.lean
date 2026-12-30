/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.GridCharge

@[expose] public section

/-!
# Restricting an alternating line to a chamber

Translate the bottom of the chamber to zero. A cut at either end
must miss every live request, including the temporary pieces.
-/

namespace DSA.Hardness.Grid
open Finset Spacing Spacing.Division

structure Chamber where
  lo : ℕ
  hi : ℕ

namespace Chamber
variable (c : Chamber) {H w a : ℕ}

abbrev span := 0 + (c.hi-c.lo)

def cut (x h : ℕ) := x+h ≤ c.lo ∨ c.hi ≤ x ∨ c.lo ≤ x ∧ x+h ≤ c.hi

def between (X : Finset ℕ) := (Ico c.lo c.hi ∩ X).image (· - c.lo)

theorem mem {x : ℕ} {X : Finset ℕ} :
    x ∈ c.between X ↔ x < c.span ∧ c.lo+x ∈ X := by
  unfold between span
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨l,u⟩ := mem_Ico.mp (mem_inter.mp hz).1
    rw [Nat.add_sub_of_le l]
    exact ⟨by omega,(mem_inter.mp hz).2⟩
  · rintro ⟨h,hx⟩
    exact mem_image.mpr ⟨c.lo+x,mem_inter.mpr ⟨mem_Ico.mpr (by omega),hx⟩,by omega⟩

theorem distribute (X Y : Finset ℕ) :
    c.between (X ∪ Y) = c.between X ∪ c.between Y := by
  unfold between
  rw [inter_union_distrib_left,image_union]

def line (s : Line H w) (g : ∀ x ∈ s.all, c.cut x w) : Line c.span w where
  red := c.between s.red
  blue := c.between s.blue
  pos := s.pos
  colors := disjoint_left.mpr fun _ hr hb =>
    disjoint_left.mp s.colors (c.mem.mp hr).2 (c.mem.mp hb).2
  top := by
    intro x hx
    rw [← distribute] at hx
    obtain ⟨hl,hm⟩ := c.mem.mp hx
    have := g _ hm
    have := s.pos
    unfold cut at *
    unfold span at *
    omega
  apart := by
    intro x hx y hy ne
    rw [← distribute] at hx hy
    have h := s.apart _ (c.mem.mp hx).2 _ (c.mem.mp hy).2 (by omega)
    unfold Separate at *
    omega

theorem mem_line {s : Line H w} {g : ∀ x ∈ s.all, c.cut x w} {x : ℕ} :
    x ∈ (c.line s g).all ↔ x < c.span ∧ c.lo+x ∈ s.all := by
  rw [Line.all,line,← distribute,mem]
  rfl

structure Clean (p : Phase H a w) : Prop where
  row : ∀ k, ∀ x ∈ p.rows k, c.cut x (size k*a)
  wall : ∀ x ∈ p.walls, c.cut x w

def phase (p : Phase H a w) (g : c.Clean p) : Phase c.span a w where
  rows k := c.between (p.rows k)
  walls := c.between p.walls
  occ _ := ∅
  pos := p.pos
  thick := p.thick
  top := by
    intro k x hx
    obtain ⟨hl,hm⟩ := c.mem.mp hx
    have := g.row k _ hm
    unfold cut at *
    unfold span at *
    omega
  clear := by
    intro k x hx y hy
    have := p.clear k _ (c.mem.mp hx).2 _ (c.mem.mp hy).2
    unfold Separate at *
    omega
  apart := by
    intro j k hk l hl x hx y hy ne
    have := p.apart j k hk l hl _ (c.mem.mp hx).2 _ (c.mem.mp hy).2
      (ne.imp_right fun h e => h (Nat.add_left_cancel e))
    unfold Separate at *
    omega
  cover _ := empty_subset _

theorem translate {x z h : ℕ} (hz : z < c.span)
    (hx : c.cut x h) (e : c.lo+z ∈ Ico x (x+h)) :
    x-c.lo < c.span ∧ c.lo+(x-c.lo) = x ∧ z ∈ Ico (x-c.lo) (x-c.lo+h) := by
  have := mem_Ico.mp e
  unfold cut at hx
  unfold span at *
  rw [mem_Ico]
  omega

theorem coverage {p : Phase H a w} (g : c.Clean p) {v : Fin 5 → Finset ℕ}
    (inside : ∀ j, ∀ z < c.span, c.lo+z ∈ p.occ j ∨ c.lo+z ∈ v j) :
    Covered (c.phase p g) (fun j => c.between (v j)) := by
  intro j z hz
  obtain ⟨hl,hn⟩ := mem_sdiff.mp hz
  have hl := mem_range.mp hl
  have e := (inside j z hl).resolve_right (fun h => hn (c.mem.mpr ⟨hl,h⟩))
  rcases mem_union.mp (p.cover j e) with hr | hw
  · obtain ⟨k,hk,hz⟩ := mem_biUnion.mp hr
    obtain ⟨x,hx,hz⟩ := mem_biUnion.mp hz
    obtain ⟨h,e,m⟩ := c.translate hl (g.row k x hx) hz
    exact mem_union_left _ (mem_biUnion.mpr ⟨k,hk,mem_biUnion.mpr
      ⟨x-c.lo,c.mem.mpr ⟨h,e.symm ▸ hx⟩,m⟩⟩)
  · obtain ⟨x,hx,hz⟩ := mem_biUnion.mp hw
    obtain ⟨h,e,m⟩ := c.translate hl (g.wall x hx) hz
    exact mem_union_right _ (mem_biUnion.mpr ⟨x-c.lo,c.mem.mpr ⟨h,e.symm ▸ hx⟩,m⟩)

def localRound {K D : ℕ} {s : Line (K+D) (21*a)} {t : Line (K+D) (7*a)}
    (R : TwoPhases K D a s t) (gs : ∀ x ∈ s.all, c.cut x (21*a))
    (gt : ∀ x ∈ t.all, c.cut x (7*a)) (hr : c.Clean R.red) (hb : c.Clean R.blue) :
    TwoPhases 0 (c.hi-c.lo) a (c.line s gs) (c.line t gt) where
  red := c.phase R.red hr
  blue := c.phase R.blue hb
  red_start := congrArg c.between R.red_start
  red_walls := congrArg c.between R.red_walls
  blue_start := congrArg c.between R.blue_start
  blue_walls := by
    change c.between R.blue.walls = _
    rw [R.blue_walls]
    simp only [Phase.outer,distribute,phase]
  red_end := by
    change c.between t.red = _
    rw [R.red_end]
    simp only [Phase.outer,distribute,phase]
  blue_end := by
    change c.between t.blue = _
    rw [R.blue_end]
    simp only [Phase.outer,distribute,phase]
  red_inside _ := empty_subset _
  red_full _ := rfl
  blue_inside _ := empty_subset _
  blue_full _ := rfl

end Chamber
end DSA.Hardness.Grid
