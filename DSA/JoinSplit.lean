/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinGroups
public import DSA.Queue

@[expose] public section

/-!
# Splitting a family of height-two requests

The middle summand carries the designated pairs. Give the two unit
copies their shared lifetime and keep all other labels unchanged.
-/

namespace DSA.Join
open Finset

abbrev Together (ι π τ : Type) := ι ⊕ π ⊕ τ
abbrev Apart (ι π τ : Type) := ι ⊕ (π × Fin 2) ⊕ τ

variable {ι π τ : Type}

def joinTag : Apart ι π τ → Together ι π τ := Sum.map id (Sum.map Prod.fst id)

def cut (Y : Instance (Together ι π τ)) : Instance (Apart ι π τ) where
  start i := Y.start (joinTag i)
  stop i := Y.stop (joinTag i)
  height := Sum.elim (fun i => Y.height (.inl i))
    (Sum.elim (fun _ => 1) (fun i => Y.height (.inr (.inr i))))
  valid i := Y.valid (joinTag i)
  pos := by
    rintro (i|i|i)
    · exact Y.pos _
    · exact zero_lt_one
    · exact Y.pos _

variable [Fintype ι] [Fintype π] [Fintype τ]

theorem cut_join {Y : Instance (Together ι π τ)} (hy : ∀ i, Y.height (.inr (.inl i)) = 2) :
    Formed (cut Y) Y joinTag := by
  classical
  refine ⟨fun _ => rfl,fun _ => rfl,?_⟩
  rintro (i|i|i)
  · have he : fiber (@joinTag ι π τ) (.inl i) = {.inl i} := by
      ext (j|j|j) <;> simp [joinTag]
    rw [he,sum_singleton]
    rfl
  · have he : fiber (@joinTag ι π τ) (.inr (.inl i)) =
        {Sum.inr (.inl (i,0)),Sum.inr (.inl (i,1))} := by
      ext (j|⟨j,a⟩|j) <;> simp [joinTag]
      have hv : a = 0 ∨ a = 1 := by omega
      tauto
    rw [he,sum_insert (by simp),sum_singleton,hy]
    change (2:ℚ) = 1 + 1
    norm_num
  · have he : fiber (@joinTag ι π τ) (.inr (.inr i)) = {Sum.inr (.inr i)} := by
      ext (j|j|j) <;> simp [joinTag]
    rw [he,sum_singleton]
    rfl

omit [Fintype ι] [Fintype π] [Fintype τ] in
theorem cut_limited {Y : Instance (Together ι π τ)} (hy : ∀ i, Y.height (.inr (.inl i)) = 2) :
    Limited (cut Y) Y joinTag 2 := by
  rintro (i|i|i)
  · exact Or.inl rfl
  · exact Or.inr (hy i.1).le
  · exact Or.inl rfl

omit [Fintype ι] [Fintype π] [Fintype τ] in
theorem cut_queue {δ : Type} {Y : Instance (Together ι π τ)} {id : Together ι π τ → δ}
    (h : Queue.Compatible Y id)
    (hs : ∀ i : Together ι π τ, ∀ j, id i = id (.inr (.inl j)) → ∃ k, i = .inr (.inl k)) :
    Queue.Compatible (cut Y) (id ∘ joinTag) := by
  intro i j he
  obtain ⟨hh,hg⟩ := h (joinTag i) (joinTag j) he
  refine ⟨?_,hg⟩
  cases i with
  | inl a =>
    rcases j with b|b|b
    · exact hh
    · obtain ⟨_,hb⟩ := hs (.inl a) b.1 he
      cases hb
    · exact hh
  | inr i =>
    cases i with
    | inl a =>
      rcases j with b|b|b
      · obtain ⟨_,hb⟩ := hs (.inl b) a.1 he.symm
        cases hb
      · exact rfl
      · obtain ⟨_,hb⟩ := hs (.inr (.inr b)) a.1 he.symm
        cases hb
    | inr a =>
      rcases j with b|b|b
      · exact hh
      · obtain ⟨_,hb⟩ := hs (.inr (.inr a)) b.1 he
        cases hb
      · exact hh

end DSA.Join
