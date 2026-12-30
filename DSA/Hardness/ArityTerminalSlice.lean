/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityCountWindow
public import DSA.Hardness.ArityTerminalWindow
public import DSA.Hardness.ArityBand

@[expose] public section

/-!
# Absolute singleton windows inside a chamber

The separators at the beginning of a phase may be old parents or
the children already produced by the other phase. Their cells remain
blocked throughout the phase.
-/

namespace DSA.Hardness.Arity.Phase
open Finset Spacing

variable {ι : Type} {H r a D d : ℕ} {B : Grid.Band ι H} {blocked R C : Finset ℕ}
    (P : Phase B r a D blocked R)

def box (B : Grid.Band ι H) (i : ι) := Ico (B.c i).lo (B.c i).hi
def singles (B : Grid.Band ι H) (i : ι) (R C : Finset ℕ) :=
  solo (box B i ∩ R) (box B i ∩ C)

structure Enclosed (C : Finset ℕ) (i : ι) (lo hi : ℕ → ℕ) : Prop where
  inside : ∀ x ∈ singles B i R C, lo x ≤ x ∧ x+21*(r*a) ≤ hi x
  chamber : ∀ x ∈ singles B i R C, (B.c i).lo ≤ lo x ∧ hi x ≤ (B.c i).hi
  apart : ∀ x ∈ singles B i R C, ∀ y ∈ singles B i R C, x ≠ y → hi x ≤ lo y ∨ hi y ≤ lo x
  clear : ∀ x ∈ singles B i R C, Disjoint (Ico (lo x) (hi x)) blocked
  cut : ∀ x ∈ singles B i R C, ∀ p : Piece r, ∀ y ∈ P.row p,
    y + units p*a ≤ lo x ∨ hi x ≤ y ∨ lo x ≤ y ∧ y + units p*a ≤ hi x
  quiet : ∀ x ∈ singles B i R C, Quiet (lo x) (hi x) (box B i ∩ C)
  width : ∀ x ∈ singles B i R C,
    hi x - lo x ≤ 21*(r*a) + (Ico (lo x) (hi x) ∩ P.holes 0).card

private theorem avoid {p v : ℕ} (hv : 0 < v) (hd : 0 < d)
    (free : ∀ t ∈ Ico p (p+v), t ∉ B.walls ∪ blocked)
    (he : blocked = cells C d) (y : ℕ) (hy : y ∈ C) : Separate p v y d := by
  unfold Separate
  by_contra! h
  apply free (max p y) (mem_Ico.mpr (by omega))
  rw [he]
  exact mem_union_right _ (mem_cells.mpr ⟨y,hy,by omega⟩)

theorem enclose (i : ι) (hw : 0 < 21*(r*a)) (ha : 0 < a) (hd : 0 < d)
    (he : blocked = cells C d) (hc : ∀ y ∈ C, (B.c i).cut y d) :
    ∃ lo hi, P.Enclosed C i lo hi := by
  let c := B.c i
  let w := 21*(r*a)
  let X := box B i ∩ R
  let Y := box B i ∩ C
  have top (x) (hx : x ∈ X) : x+w ≤ c.hi := by
    obtain ⟨hin,hr⟩ := mem_inter.mp hx
    have := mem_Ico.mp hin
    have h := P.old_cut i x hr
    unfold Grid.Chamber.cut at h
    unfold w c
    omega
  have sep (x) (hx : x ∈ X) (y) (hy : y ∈ Y) : Separate x w y d :=
    avoid hw hd (P.old_free x (mem_inter.mp hx).2) he y (mem_inter.mp hy).2
  let W := windows c.hi w d X Y hw hd top sep
  let lo (x : ℕ) := max c.lo (W.lo x)
  have region (x) (hx : x ∈ solo X Y) : c.lo ≤ lo x ∧ W.hi x ≤ c.hi :=
    ⟨le_max_left _ _,W.top x hx⟩
  have clear (x) (hx : x ∈ solo X Y) : Disjoint (Ico (lo x) (W.hi x)) blocked := by
    refine disjoint_left.mpr ?_
    intro z hz h
    rw [he] at h
    obtain ⟨y,hy,l,u⟩ := mem_cells.mp h
    have := mem_Ico.mp hz
    have := region x hx
    have hc' : c.cut y d := hc y hy
    unfold Grid.Chamber.cut at hc'
    have hY : y ∈ Y := mem_inter.mpr ⟨mem_Ico.mpr
      (show c.lo ≤ y ∧ y < c.hi by omega),hy⟩
    rcases W.clear x hx y hY with e | e <;> unfold lo at * <;> omega
  refine ⟨lo,W.hi,?_,region,?_,clear,?_,?_,?_⟩
  · intro x hx
    have l : c.lo ≤ x := (mem_Ico.mp (mem_inter.mp (mem_solo.mp hx).1).1).1
    exact ⟨max_le l (W.inside x hx).1,(W.inside x hx).2⟩
  · intro x hx y hy hn
    exact (W.apart x hx y hy hn).imp (fun e => e.trans (le_max_right _ _))
      (fun e => e.trans (le_max_right _ _))
  · intro x hx p y hy
    have hp : 0 < units p*a := Nat.mul_pos (by have := sizes p; omega) ha
    have hcut : c.cut y (units p*a) := P.cut i p y hy
    have := W.top x hx
    rcases hcut with l | u | ⟨l,u⟩
    · exact Or.inl (l.trans (le_max_left _ _))
    · exact Or.inr (Or.inl (this.trans u))
    have h := W.cut x hx u (fun z hz =>
      avoid hp hd (P.free p y hy) he z (mem_inter.mp hz).2)
    unfold lo
    omega
  · intro x hx y hy
    rcases W.clear x hx y hy with e | e <;> unfold lo <;> omega
  · intro x hx
    have sub : Ico (lo x) (W.hi x) ⊆ Ico x (x+w) ∪
        (Ico (lo x) (W.hi x) ∩ P.holes 0) := by
      intro z hz
      have ⟨hl,hu⟩ := region x hx
      have ⟨l,u⟩ := mem_Ico.mp hz
      by_cases h : z ∈ cells R w
      · obtain ⟨y,hy,ll,uu⟩ := mem_cells.mp h
        have hcut : c.cut y w := P.old_cut i y hy
        unfold Grid.Chamber.cut at hcut
        have yX : y ∈ X := mem_inter.mpr ⟨mem_Ico.mpr
          (show c.lo ≤ y ∧ y < c.hi by omega),hy⟩
        have hc' := W.cut x hx (top y yX) (sep y yX)
        have hw' : 0 < w := hw
        have eq := W.unique x hx y yX (by unfold lo at l; omega) (by omega)
        exact mem_union_left _ (mem_Ico.mpr (by omega))
      refine mem_union_right _ (mem_inter.mpr ⟨hz,?_⟩)
      rw [P.holes_zero]
      exact mem_sdiff.mpr ⟨mem_range.mpr (u.trans_le (hu.trans (B.high i))),
        fun e => (mem_union.mp e).elim
          (B.clear i z (mem_Ico.mpr ⟨hl.trans l,u.trans_le hu⟩))
          (fun f => (mem_union.mp f).elim (disjoint_left.mp (clear x hx) hz) h)⟩
    have e := (card_le_card sub).trans (card_union_le _ _)
    simpa only [Nat.card_Ico,Nat.add_sub_cancel_left] using e

end DSA.Hardness.Arity.Phase
