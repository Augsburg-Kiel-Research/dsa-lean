/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.GridBand
import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Exact rooms in one chamber

The terminal count can vary from chamber to chamber. Charge each
candidate of excessive width to one vacant cell at the last snapshot.
-/

namespace DSA.Hardness.Grid
open Finset Spacing Trimming Prefix

variable {H w m : ℕ}

theorem exact_local {s : Line (0+H) w} (d : s.Mark (2*m-1)) {v : Finset ℕ}
    (cover : ∀ z < 0+H, z ∈ s.all.biUnion (fun x => Ico x (x+w)) ∨ z ∈ v) :
    m ≤ ((redTests d.kept (2*m-1)).filter (fun p => d.redHi p - d.redLo p = w)).card +
      potential d + v.card := by
  let T := redTests d.kept (2*m-1)
  let F := T.filter (fun p => ¬ d.redHi p - d.redLo p = w)
  have pick (i : ℕ) (hi : i ∈ F) : ∃ z ∈ v, d.redLo i ≤ z ∧ z < d.redHi i := by
    obtain ⟨hit,hne⟩ := mem_filter.mp hi
    have free : ¬ Ico (d.redLo i) (d.redHi i) ⊆ s.all.biUnion (fun x => Ico x (x+w)) := by
      intro sub
      have eq := d.occupied_gap i hit
      rw [inter_eq_left.mpr sub] at eq
      have h := congrArg Finset.card eq
      rw [Nat.card_Ico,Nat.card_Ico,Nat.add_sub_cancel_left] at h
      exact hne h
    obtain ⟨z,hz,hf⟩ := not_subset.mp free
    exact ⟨z,(cover z ((mem_Ico.mp hz).2.trans_le (d.red_top i hit))).resolve_left hf,
      mem_Ico.mp hz⟩
  choose! f hf hr using pick
  have hc : F.card ≤ v.card := by
    refine card_le_card_of_injOn f (fun p hp => hf p hp) ?_
    intro i hi j hj eq
    by_contra ne
    have := d.red_disjoint _ _ (mem_filter.mp hi).1 (mem_filter.mp hj).1 ne
    have := hr i hi
    have := hr j hj
    omega
  have count := card_filter_add_card_filter_not (s := T) (fun p => d.redHi p - d.redLo p = w)
  have := d.candidate_count
  unfold F T at *
  unfold potential
  omega

theorem gaps_local {s : Line (0+H) w} (d : s.Mark (2*m-1)) {v : Finset ℕ}
    (cover : ∀ z < 0+H, z ∈ s.all.biUnion (fun x => Ico x (x+w)) ∨ z ∈ v) :
    ∃ A : Finset ℕ, Gaps (0+H) w s.blue A ∧ A ⊆ s.red ∧
      m ≤ A.card + potential d + v.card := by
  let good := (redTests d.kept (2*m-1)).filter (fun p => d.redHi p - d.redLo p = w)
  have he (i) (hi : i ∈ good) : d.redLo i + w = d.redHi i := by
    obtain ⟨hit,hgap⟩ := mem_filter.mp hi
    have := d.red_bounds _ hit
    omega
  have goodT (i) (hi : i ∈ good) : i ∈ redTests d.kept (2*m-1) := (mem_filter.mp hi).1
  have dis (i) (hi : i ∈ good) (j) (hj : j ∈ good) (hn : i ≠ j) :
      d.redLo i+w ≤ d.redLo j ∨ d.redLo j+w ≤ d.redLo i := by
    rw [he i hi, he j hj]
    exact d.red_disjoint _ _ (goodT _ hi) (goodT _ hj) hn
  have inj : Set.InjOn d.redLo ↑good := by
    intro i hi j hj eq
    by_contra hn
    have := dis i hi j hj hn
    have := s.pos
    omega
  refine ⟨good.image d.redLo,⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    rw [he _ hi]
    exact d.red_top _ (goodT _ hi)
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact d.red_left _ (goodT _ hi)
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    rw [he _ hi]
    exact d.red_right _ (goodT _ hi)
  · intro p hp z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    rw [he _ hi]
    exact d.red_clear _ (goodT _ hi) z hz
  · intro p hp q hq hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    exact dis _ hi _ hj (fun e => hn (congrArg d.redLo e))
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    have := he i hi
    have := d.red_bounds i (goodT i hi)
    rw [show d.redLo i = d.x i by omega]
    exact d.red i (mem_redTests (goodT i hi)).1 (mem_redTests (goodT i hi)).2.1
  · rw [card_image_of_injOn inj]
    exact exact_local d cover

end DSA.Hardness.Grid
