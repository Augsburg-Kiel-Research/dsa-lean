/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupScatterRead

@[expose] public section

namespace DSA.RAM.Grouping.Bridge
open Exact Exact.Term AuxCatalogue
open scoped DSA.RAM.Block

variable {B a b k l d i j y x q w : ℕ} {m n t v : Mem} {I : Words}
    {ι : Type} {D : AuxCatalogue.Data ι B} {p : D.Group} {xs : List ι}

open UnitHeap.Multi
variable {c : Cmd}

variable {ys zs : List ℕ} {num den : ℕ → ℕ} {u : Mem}
variable {f : ℕ → ℕ}

theorem placed (p : D.Group) (y : ℕ → ℚ)
    (hy : Box.Inside (ranked p) ((1+D.τ)*D.τ^18) (List.range p.members.length) y)
    (he : ∀ i < p.members.length, 0 < den i ∧ Code (den i) (y i) (num i))
    (hn : ∀ i < p.members.length, t (loc 11 (D.tag (old p i))) = num i)
    (hd : ∀ i < p.members.length, t (loc 10 (D.tag (old p i))) = den i) :
    AuxCatalogue.Placed D t p.label := by
  classical
  let ix (a : ι) := p.members.idxOf a
  have hj (a : ι) (ha : a ∈ p.label.val) : ix a < p.members.length :=
    List.idxOf_lt_length_iff.mpr (p.mem.mpr ha)
  have old_ix (a : ι) (ha : a ∈ p.label.val) : old p (ix a) = a := by
    rw [old_get (hj a ha)]
    exact List.getElem_idxOf (hj a ha)
  have hv (a : ι) (ha : a ∈ p.label.val) : (ranked p).height (ix a) = D.X.height a :=
    congrArg D.X.height (old_ix _ ha)
  refine ⟨fun a => y (ix a),⟨?_,?_,?_⟩,?_⟩
  · intro a ha
    exact hy.bottom _ (List.mem_range.mpr (hj a (Finset.mem_toList.mp ha)))
  · intro a ha
    have hu := Finset.mem_toList.mp ha
    simpa only [hv _ hu] using hy.top _ (List.mem_range.mpr (hj _ hu))
  · intro a ha b hb hab hm
    have hu := Finset.mem_toList.mp ha
    have hw := Finset.mem_toList.mp hb
    have hn' : ix a ≠ ix b := fun he => hab
      ((old_ix a hu).symm.trans ((congrArg (old p) he).trans (old_ix b hw)))
    have hh := hy.sep _ (List.mem_range.mpr (hj _ hu)) _ (List.mem_range.mpr (hj _ hw))
      hn' (meet _ _ _ (by rw [old_ix _ hu,old_ix _ hw];exact hm))
    rw [hv _ hu,hv _ hw] at hh
    exact hh
  · intro a ha
    have hv₁ := hn _ (hj a ha)
    have hv₂ := hd _ (hj a ha)
    rw [old_ix _ ha] at hv₁ hv₂
    rw [hv₁,hv₂]
    exact he _ (hj a ha)

theorem Returned.allow (h : Returned D m n a ys) (p : D.Group) :
    Area (footprint D p.label) m n := by
  intro i hi
  by_cases hh : i < D.a
  · exact h.low _ hh (fun e => hi (.inl (by rw [e];unfold side;decide)))
  exact h.high i (by by_contra! h';exact hi (.inr (.inl ⟨by omega,h'⟩)))

def distribute := scatter 11 1 ▷ scatter 10 2

theorem distribute_spec (hl : Local D p.members m l) (h : Returned D m n a (encode num den zs))
    (ha : D.a ≤ a) (hz : Order p zs) (hn : Small B n) (hi : Exact.Valid B I) (y : ℕ → ℚ)
    (hy : Box.Inside (ranked p) ((1+D.τ)*D.τ^18) (List.range p.members.length) y)
    (he : ∀ i < p.members.length, 0 < den i ∧ Code (den i) (y i) (num i)) :
    ∃ t, Runs B I distribute n t (6*zs.length+4) ∧ Area (footprint D p.label) m t ∧
      AuxCatalogue.Placed D t p.label := by
  have hs := source hl h ha hz
  have hu := get_id num den zs
  obtain ⟨u,hr,hw,hnum⟩ := scatter_spec hs hu (get_num num den zs) hn I
    (by decide : 11 = 10 ∨ 11 = 11)
  obtain ⟨t,ht,ht',hden⟩ := scatter_spec (hs.keep hw (by decide)) hu (get_den num den zs)
    (remains_small hr hi hn) I (by decide : 10 = 10 ∨ 10 = 11)
  have hall := hr.seq ht
  have hf := (h.allow p).trans
    ((changes.allow p (by decide) hw).trans (changes.allow p (by decide) ht'))
  refine ⟨_,hall.weaken (by omega),hf,placed p y hy he ?_ hden⟩
  intro i hi
  exact (ht' _ (changes.col p (by decide) (by decide) (by decide) _)).trans (hnum _ hi)

end DSA.RAM.Grouping.Bridge
