/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Wire
public import DSA.Hardness.SourceSizeTransfer

@[expose] public section

namespace DSA.Hardness.Wire
open Finset Triples

/-- A raw binary input carries the accuracy denominator, the claimed
peak and a list of half-open lifetimes and positive heights. -/
abbrev Query := ℕ × ℕ × List Job

def Proper (s : List Job) : Prop :=
  ∀ i : Fin s.length, (s.get i).1 < (s.get i).2.1 ∧ 0 < (s.get i).2.2

def read (s : List Job) (h : Proper s) : Instance (Fin s.length) where
  start i := (s.get i).1
  stop i := (s.get i).2.1
  height i := (s.get i).2.2
  valid i := by exact_mod_cast (h i).1
  pos i := by exact_mod_cast (h i).2

variable {J : Type} {P : Prefix J} {s : List Job} {K d : ℕ}

theorem Prints.proper (h : Prints (job P) s) : Proper s := by
  obtain ⟨e,he⟩ := h.index
  intro i
  rw [he]
  exact ⟨P.valid _,P.pos _⟩

private theorem pull {I : Type} {X : Instance I} {Y : Instance J}
    (e : I ≃ J) (hs : ∀ i, X.start i = Y.start (e i))
    (hf : ∀ i, X.stop i = Y.stop (e i))
    (hh : ∀ i, X.height i = Y.height (e i)) {H : ℝ} (h : Y.Feasible H) :
    X.Feasible H := by
  obtain ⟨y,h⟩ := h
  refine ⟨y ∘ e,h.nonneg,fun i => h.bottom (e i),?_,?_⟩
  · intro i
    rw [hh]
    exact h.top _
  · intro i j ne meet
    rw [hh,hh]
    apply h.sep _ _ (e.injective.ne ne)
    simpa only [Instance.Meet,hs,hf] using meet

theorem Prints.feasible (h : Prints (job P) s) (hs : Proper s) (H : ℝ) :
    (read s hs).Feasible H ↔ P.input.Feasible H := by
  obtain ⟨e,he⟩ := h.index
  constructor
  · apply pull e.symm
    all_goals intro j; simp only [read,he,job,Prefix.input,Equiv.apply_symm_apply]
  · apply pull e
    all_goals intro j; simp only [read,he,job,Prefix.input]

theorem Prints.peak [Fintype J] (h : Prints (job P) s) (hs : Proper s) :
    (read s hs).peak = P.input.peak := by
  obtain ⟨e,he⟩ := h.index
  have eq (t : ℚ) : (read s hs).load t = P.input.load t := by
    unfold Instance.load Instance.live
    rw [sum_filter,sum_filter]
    refine Fintype.sum_equiv e _ _ ?_
    intro i
    simp only [read,he,job,Prefix.input,Instance.Active]
    congr 1
  exact le_antisymm ((read s hs).peak_le fun t => (eq t).le.trans (P.input.load_le_peak t))
    (P.input.peak_le fun t => (eq t).ge.trans ((read s hs).load_le_peak t))

structure Valid (x : Query) : Prop where
  proper : Proper x.2.2
  positive : 0 < x.1
  low : 2 ≤ x.2.1
  bounded : x.2.1 ≤ 2^x.1
  peak : (read x.2.2 proper).peak = x.2.1
  length : x.2.2.length ≤ x.2.1
  fields : ∀ i, (x.2.2.get i).2.1 ≤ x.2.1 ∧ (x.2.2.get i).2.2 ≤ x.2.1

theorem Prints.valid [Fintype J] (h : Prints (job P) s) (size : SizeBound P K)
    (hd : 0 < d) (hk : K ≤ 2^d) : Valid (d,K,s) := by
  obtain ⟨e,he⟩ := h.index
  refine ⟨h.proper,hd,size.low,hk,(h.peak h.proper).trans size.peak,?_,?_⟩
  · have eq := Fintype.card_congr e
    rw [Fintype.card_fin] at eq
    exact eq.le.trans size.jobs
  · intro i
    change (s.get i).2.1 ≤ K ∧ (s.get i).2.2 ≤ K
    rw [he]
    exact ⟨(size.fields _).2.1,(size.fields _).2.2.2⟩

/-- Only instances at peak and instances strictly above the
approximation threshold constrain a separating language. -/
def Separates (A : Set Query) : Prop :=
  ∀ x : Query, ∀ h : Valid x,
    ((read x.2.2 h.proper).Feasible x.2.1 → x ∈ A) ∧
    (x ∈ A → (read x.2.2 h.proper).Feasible ((1+1/(x.1 : ℝ))*x.2.1))

end DSA.Hardness.Wire
