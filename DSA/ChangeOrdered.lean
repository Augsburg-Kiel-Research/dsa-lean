/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeDisjoint

@[expose] public section

/-!
# Ordered sequences of disjoint intersections between two slots

The endpoints are half-open. The last occupied slot condition is
therefore expressed using the excluded right endpoint.
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {X : Instance ι} {y : ι → ℝ} {S A : Finset ι}
    {w v : ι → ι → ℝ} {B H : ℝ} {i j : ι}


variable {x z : ℚ} {e f : ι × ι} {J : Finset (ι × ι)}

def Inner (X : Instance ι) (x z : ℚ) (e : ι × ι) :=
  X.Active e.1 x ∧ X.Active e.2 z ∧ X.Meet e.1 e.2 ∧
  ¬X.Active e.2 x ∧ ¬X.Active e.1 z

theorem Inner.ends (hx : x ≤ z) (h : Inner X x z e) :
    x < X.start e.2 ∧ X.start e.2 < X.stop e.1 ∧ X.stop e.1 ≤ z ∧
    first X e = X.start e.2 ∧ last X e = X.stop e.1 := by
  obtain ⟨hl,hr,hm,ha,hb⟩ := h
  have hh : x < X.start e.2 := lt_of_not_ge (fun h => ha ⟨h,hx.trans_lt hr.2⟩)
  have he : X.stop e.1 ≤ z := le_of_not_gt (fun h => hb ⟨hl.1.trans hx,h⟩)
  exact ⟨hh,hm.2,he,max_eq_right (hl.1.trans hh.le),min_eq_left (he.trans hr.2.le)⟩

theorem Inner.before (hx : x ≤ z) (h : Inner X x z e) (h' : Inner X x z f)
    (hj : Stabbing.Apart (first X) (last X) J) (he : e ∈ J) (hf : f ∈ J)
    (hn : e ≠ f) (hle : X.start e.2 ≤ X.start f.2) : X.stop e.1 ≤ X.start f.2 := by
  obtain ⟨_,_,_,hl,hr⟩ := h.ends hx
  obtain ⟨_,hv,_,hl',hr'⟩ := h'.ends hx
  by_contra! hh
  exact hj _ he _ hf hn (X.start f.2) ⟨hl.trans_le hle,hh.trans_eq hr.symm⟩
    ⟨hl'.le,hv.trans_eq hr'.symm⟩

theorem Inner.staircase (hx : x ≤ z) (h : Inner X x z e) (h' : Inner X x z f)
    (hj : Stabbing.Apart (first X) (last X) J) (he : e ∈ J) (hf : f ∈ J) :
    X.Meet e.1 f.2 ↔ X.start f.2 ≤ X.start e.2 := by
  constructor
  · intro hm
    by_contra! hl
    have hn : e ≠ f := fun he => hl.ne (congrArg (fun g : ι × ι => X.start g.2) he)
    exact hm.2.not_ge (h.before hx h' hj he hf hn hl.le)
  · intro hl
    exact ⟨h.1.1.trans_lt (hx.trans_lt h'.2.1.2),hl.trans_lt h.2.2.1.2⟩

theorem endpoints (hj : Stabbing.Apart (first X) (last X) J) (x z : ℚ) :
    (J.filter fun e => Stabbing.At (first X) (last X) e x ∨
      Stabbing.At (first X) (last X) e z).card ≤ 2 := by
  have one (u : ℚ) :
      (J.filter fun e => Stabbing.At (first X) (last X) e u).card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    obtain ⟨he,h₁⟩ := mem_filter.mp he
    obtain ⟨hf,h₂⟩ := mem_filter.mp hf
    exact by_contra fun hn => hj _ he _ hf hn _ h₁ h₂
  rw [filter_or]
  exact (card_union_le _ _).trans (Nat.add_le_add (one x) (one z))

end
end DSA.Batch.Change
