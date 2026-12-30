/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinCrossings

@[expose] public section

/-!
# Finite levels and connected components of the binary crossing tree

The vertices of a tree of depth h are words of length at most h.
The root is the empty word, every non-root has one shorter neighbor
and every vertex has at most two longer neighbors. Components after
removals are defined by paths of crossing edges through surviving
vertices.
-/

namespace DSA.Join.Binary
open Finset
open scoped Classical

def trees : ℕ → Finset Word
  | 0 => ∅
  | h+1 => insert [] (((trees h).image (false :: ·)) ∪ ((trees h).image (true :: ·)))

@[simp] theorem mem_trees {w : Word} {h : ℕ} : w ∈ trees h ↔ w.length < h := by
  induction h generalizing w with
  | zero => simp [trees]
  | succ h ih =>
    cases w with
    | nil => simp [trees]
    | cons b w => cases b <;> simp [trees,ih]

theorem trees_count (h : ℕ) : (trees h).card + 1 = 2^h := by
  induction h with
  | zero => simp [trees]
  | succ h ih =>
    have hd : Disjoint ((trees h).image (false :: ·)) ((trees h).image (true :: ·)) := by
      apply disjoint_left.mpr
      intro w hw hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hw
      simp at hv
    rw [trees,card_insert_of_notMem (by simp),card_union_of_disjoint hd,
      card_image_of_injective _ (by intro i j h; simpa using h),
      card_image_of_injective _ (by intro i j h; simpa using h),pow_succ]
    omega

def words (h : ℕ) := trees (h+1) \ trees h

@[simp] theorem mem_words {w : Word} {h : ℕ} : w ∈ words h ↔ w.length = h := by
  simp [words]
  omega

theorem words_count (h : ℕ) : (words h).card = 2^h := by
  have hh : trees h ⊆ trees (h+1) := fun _ hw =>
    mem_trees.mpr ((mem_trees.mp hw).trans (Nat.lt_succ_self _))
  rw [words,card_sdiff_of_subset hh]
  have hu := trees_count h
  have hv := trees_count (h+1)
  rw [pow_succ] at hv
  omega

theorem parent_unique (w : Word) (hw : w ≠ []) :
    ∃! v, (span v).cross (span w) ∧ v.length < w.length := by
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton w b ih =>
    refine ⟨w,⟨(crossing _ _).mpr (Or.inr ⟨b,rfl⟩),by simp⟩,?_⟩
    rintro u ⟨he,hl⟩
    rcases (crossing _ _).mp he with ⟨c,rfl⟩|⟨c,hc⟩
    · simp at hl
    · have hh := congrArg List.dropLast hc
      simpa using hh.symm

theorem degree_three (h : ℕ) (u : Word) :
    ((trees (h+1)).filter fun v => (span u).cross (span v)).card ≤ 3 := by
  let A : Finset Word := {u.dropLast,u++[false],u++[true]}
  have hs : ((trees (h+1)).filter fun v => (span u).cross (span v)) ⊆ A := by
    intro v hv
    rcases (crossing _ _).mp (mem_filter.mp hv).2 with ⟨b,rfl⟩|⟨b,rfl⟩
    · simp [A]
    · cases b <;> simp [A]
  have hc : A.card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_insert_le _ _).trans (by simp)) _)
  exact (card_le_card hs).trans hc

inductive Reach (keep : Word → Prop) (u : Word) : Word → Prop
  | here (hu : keep u) : Reach keep u u
  | step {v w} (hr : Reach keep u v) (he : (span v).cross (span w))
      (hw : keep w) : Reach keep u w

noncomputable def component (h : ℕ) (keep : Word → Prop) (u : Word) :=
  (trees (h+1)).filter fun v => Reach keep u v

def Limited (h B : ℕ) (keep : Word → Prop) : Prop :=
  ∀ u : Word, (component h keep u).card ≤ B

theorem whole (u v : Word) (keep : Word → Prop)
    (hk : ∀ w, u <+: w → w <+: (u++v) → keep w) : Reach keep u (u++v) := by
  induction v using List.reverseRecOn with
  | nil => rw [List.append_nil] at hk ⊢; exact .here (hk _ (List.prefix_refl _) (List.prefix_refl _))
  | append_singleton v b ih =>
    rw [← List.append_assoc] at hk ⊢
    have hu := ih (fun w h₁ h₂ => hk w h₁ (h₂.trans (List.prefix_append _ _)))
    exact .step hu ((crossing _ _).mpr (Or.inr ⟨b,rfl⟩))
      (hk _ ((List.prefix_append _ _).trans (List.prefix_append _ _)) (List.prefix_refl _))

theorem connected (h : ℕ) (v : Word) (hv : v.length ≤ h) :
    Reach (fun w => w.length ≤ h) [] v := by
  simpa using whole [] v (fun w => w.length ≤ h) (fun _ _ hp => hp.length_le.trans (by simpa))

end DSA.Join.Binary
