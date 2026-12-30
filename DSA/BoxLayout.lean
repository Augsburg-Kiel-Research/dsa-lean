/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxDestinations
public import DSA.BoxIntervals
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-!
# Internal layouts of tiny requests

Combine ordinary and auxiliary labels by a tagged union. Internal
offsets and hosts are chosen before the destinations are specified.
-/

namespace DSA.Box

open Finset Availability

variable {ι γ β δ : Type} {X : Instance ι} {Y : Instance γ} {Z : Instance β}
    {τ : ℚ} {J S : Finset ι}

def combine (Y : Instance γ) (Z : Instance β) : Instance (γ ⊕ β) where
  start := Sum.elim Y.start Z.start
  stop := Sum.elim Y.stop Z.stop
  height := Sum.elim Y.height Z.height
  valid := by
    rintro (i|i)
    · exact Y.valid i
    · exact Z.valid i
  pos := by
    rintro (i|i)
    · exact Y.pos i
    · exact Z.pos i

theorem combine_load [Fintype γ] [Fintype β] (Y : Instance γ) (Z : Instance β)
    (w : γ ⊕ β → ℚ) (t : ℚ) :
    load (combine Y Z) w t = load Y (fun i => w (.inl i)) t + load Z (fun i => w (.inr i)) t := by
  rw [load,Fintype.sum_sum_type]
  rfl

theorem load_eq [Fintype γ] (Y : Instance γ) (t : ℚ) :
    Y.load t = load Y Y.height t := by
  rw [Instance.load,Instance.live,sum_filter,load]

theorem combine_total [Fintype γ] [Fintype β] (Y : Instance γ) (Z : Instance β) (t : ℚ) :
    (combine Y Z).load t = Y.load t + Z.load t := by
  rw [load_eq,load_eq Y,load_eq Z,combine_load]
  rfl

theorem combine_alloc [Fintype δ] {L : δ → ℚ → Prop} {a : γ → δ → ℚ} {b : β → δ → ℚ}
    (ha : Allocation Y L a) (hb : Allocation Z L b) :
    Allocation (combine Y Z) L (Sum.elim a b) := by
  constructor
  · rintro (i|i)
    · exact ha.pos i
    · exact hb.pos i
  · rintro (i|i)
    · exact ha.total i
    · exact hb.total i
  · rintro (i|i)
    · exact ha.allowed i
    · exact hb.allowed i

structure Layout (X : Instance ι) (τ : ℚ) (J : Finset ι) (Y : Instance γ) where
  host : ↥J → γ
  offset : ↥J → ℚ
  lifetime : ∀ (i : ↥J) t, X.Active i t → Y.Active (host i) t
  within : ∀ i : ↥J, 0 ≤ offset i ∧ offset i + X.height i ≤ (1+τ)*Y.height (host i)
  sep : ∀ i j : ↥J, i ≠ j → X.Meet i j → host i = host j →
    offset i + X.height i ≤ offset j ∨ offset j + X.height j ≤ offset i

noncomputable def Layout.join [DecidableEq ι] (l : Layout X τ (J \ S) Y) (r : Layout X τ S Z) :
    Layout X τ J (combine Y Z) where
  host i := if h : i.val ∈ S then .inr (r.host ⟨i.val,h⟩)
    else .inl (l.host ⟨i.val,mem_sdiff.mpr ⟨i.property,h⟩⟩)
  offset i := if h : i.val ∈ S then r.offset ⟨i.val,h⟩
    else l.offset ⟨i.val,mem_sdiff.mpr ⟨i.property,h⟩⟩
  lifetime i t ha := by
    by_cases h : i.val ∈ S
    · simp only [dite_eq_left h]
      exact r.lifetime ⟨i.val,h⟩ t ha
    · simp only [dite_eq_right h]
      exact l.lifetime ⟨i.val,mem_sdiff.mpr ⟨i.property,h⟩⟩ t ha
  within i := by
    by_cases h : i.val ∈ S
    · simp only [dite_eq_left h]
      exact r.within ⟨i.val,h⟩
    · simp only [dite_eq_right h]
      exact l.within ⟨i.val,mem_sdiff.mpr ⟨i.property,h⟩⟩
  sep i j hne hm he := by
    by_cases hi : i.val ∈ S <;> by_cases hj : j.val ∈ S <;>
      simp only [hi,hj,↓reduceDIte,Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq] at he ⊢
    · exact r.sep ⟨i.val,hi⟩ ⟨j.val,hj⟩ (fun h => hne (Subtype.ext (congrArg (fun x : ↥S => x.val) h))) hm he
    · exact l.sep ⟨i.val,mem_sdiff.mpr ⟨i.property,hi⟩⟩ ⟨j.val,mem_sdiff.mpr ⟨j.property,hj⟩⟩
        (fun h => hne (Subtype.ext (congrArg (fun x : ↥(J \ S) => x.val) h))) hm he

theorem ordinary_layout [DecidableEq ι] {G : Finset (Finset ι)}
    (P : Ordinary.Plan X τ J S G) (ht : 0 < τ) (h1 : τ ≤ 1) :
    Nonempty (Layout X τ (J \ S) (P.boxes ht)) := by
  obtain ⟨hw,hs⟩ := P.internal ht h1
  exact ⟨⟨P.assigned,fun i => P.offset (P.owner i) i,P.lifetime ht,hw,fun i j hn _ => hs i j hn⟩⟩

namespace Auxiliary

theorem auxiliary_layout {r : ι → ℕ} {n : ℚ → ℕ}
    (h : Root X τ S r n) (ht : 0 < τ) (h1 : τ ≤ 1/1000) (hh : ∀ i ∈ S, X.height i ≤ τ^40) :
    Nonempty (Layout X τ S (intervals X S r ht)) := by
  let host := fun i : ↥S => (⟨component X S r i,mem_components.mpr ⟨i,i.property,rfl⟩⟩ : Label X S r)
  have hm (i : ↥S) : i.val ∈ (host i).val := component_self X r i.property
  choose y hy using inside h ht h1 hh
  refine ⟨⟨host,fun i => y (host i) i,?_,?_,?_⟩⟩
  · intro i t ha
    exact (active_iff _ _ _).mpr ⟨i,hm i,ha⟩
  · intro i
    exact ⟨(hy _).bottom i (mem_toList.mpr (hm i)),(hy _).top i (mem_toList.mpr (hm i))⟩
  · intro i j hne hmeet he
    rw [he]
    exact (hy _).sep i (mem_toList.mpr (he ▸ hm i)) j (mem_toList.mpr (hm j))
      (fun he' => hne (Subtype.ext he')) hmeet

end Auxiliary
end DSA.Box
