/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ContactStrip
public import DSA.BatchWindows
public import DSA.ContactLoad

@[expose] public section

/-!
# Weighted paths and shifts

Paths start at arbitrary vertices and charge the weight of each appended
arc. The supremum of weights ending at a vertex is a feasible potential.
Thus a uniform path bound is equivalent to bounded vertex potentials.
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {X : Instance ι} {y : ι → ℝ} {S A : Finset ι}
    {w v : ι → ι → ℝ} {B H : ℝ} {i j : ι}

def Arc (X : Instance ι) (y : ι → ℝ) (i j : ι) := X.Meet i j ∧ y i < y j

theorem Arc.order (h : Arc X y i j) (hy : X.Fits y H) : y i + X.height i ≤ y j := by
  have hn : i ≠ j := fun he => h.2.ne (congrArg y he)
  exact (hy.sep i j hn h.1).resolve_right (by linarith [X.height_pos j,h.2])

inductive Path (X : Instance ι) (y : ι → ℝ) (S : Finset ι) (w : ι → ι → ℝ) : ι → ℝ → Prop
  | start {i : ι} : i ∈ S → Path X y S w i 0
  | step {i j : ι} {c : ℝ} : Path X y S w i c → j ∈ S → Arc X y i j →
      Path X y S w j (c + w i j)

theorem Path.mem {c : ℝ} (h : Path X y S w i c) : i ∈ S := by cases h <;> assumption

def Budget (X : Instance ι) (y : ι → ℝ) (S : Finset ι) (w : ι → ι → ℝ) (B : ℝ) :=
  ∀ i c, Path X y S w i c → c ≤ B

structure Potential (X : Instance ι) (y : ι → ℝ) (S : Finset ι) (w : ι → ι → ℝ) (B : ℝ) where
  z : ι → ℝ
  bound : ∀ i ∈ S, 0 ≤ z i ∧ z i ≤ B
  arc : ∀ i ∈ S, ∀ j ∈ S, Arc X y i j → z i + w i j ≤ z j

theorem Potential.budget (p : Potential X y S w B) : Budget X y S w B := by
  intro i c h
  apply le_trans _ (p.bound i h.mem).2
  induction h with
  | start hi => exact (p.bound _ hi).1
  | step h hj ha ih => exact (add_le_add_left ih _).trans (p.arc _ h.mem _ hj ha)

def Budget.potential (h : Budget X y S w B) : Potential X y S w B := by
  let scores (i : ι) := {c | Path X y S w i c}
  let z (i : ι) := sSup (scores i)
  have nonempty (i : ι) (hi : i ∈ S) : (scores i).Nonempty := ⟨0,Path.start hi⟩
  have bounded (i : ι) : BddAbove (scores i) := ⟨B,fun _ hp => h i _ hp⟩
  refine ⟨z,fun i hi => ⟨le_csSup (bounded i) (Path.start hi),
    csSup_le (nonempty i hi) (fun _ hp => h i _ hp)⟩,?_⟩
  intro i hi j hj ha
  apply le_sub_iff_add_le.mp
  apply csSup_le (nonempty i hi)
  intro c hc
  exact le_sub_iff_add_le.mpr (le_csSup (bounded j) (Path.step hc hj ha))

theorem Budget.restrict (h : Budget X y S w B) (ha : A ⊆ S)
    (hw : ∀ i ∈ A, ∀ j ∈ A, Arc X y i j → v i j ≤ w i j) : Budget X y A v B :=
  Potential.budget ⟨h.potential.z,fun i hi => h.potential.bound i (ha hi),
    fun i hi j hj he => (add_le_add_right (hw i hi j hj he) _).trans
      (h.potential.arc i (ha hi) j (ha hj) he)⟩

theorem Budget.mono (h : Budget X y S w B) (hB : B ≤ H) : Budget X y S w H :=
  fun i c hp => (h i c hp).trans hB

def bit (S : Finset ι) (i : ι) : Bool := decide (i ∈ S)

def change (S : Finset ι) (i j : ι) : ℝ := if bit S i = bit S j then 0 else 1

def gap (X : Instance ι) (y : ι → ℝ) (i j : ι) := y j - y i - X.height i

def weight (X : Instance ι) (y : ι → ℝ) (S : Finset ι) (W : ℝ) (i j : ι) :=
  max 0 (W * change S i j - gap X y i j)

theorem change_nonneg (S : Finset ι) (i j : ι) : 0 ≤ change S i j := by
  unfold change; split <;> norm_num

theorem change_one (S : Finset ι) (i j : ι) : change S i j ≤ 1 := by
  unfold change; split <;> norm_num

theorem weighted_le (hy : X.Fits y H) (hB : 0 ≤ B) (h : Arc X y i j) :
    weight X y S B i j ≤ B * change S i j := by
  unfold weight gap
  exact max_le (mul_nonneg hB (change_nonneg _ _ _)) (sub_le_self _ (by linarith [h.order hy]))

theorem Budget.weighted (hy : X.Fits y H) (h : Budget X y A (change S) B)
    {W : ℝ} (hW : 0 ≤ W) : Budget X y A (weight X y S W) (B*W) := by
  let z := h.potential
  refine Potential.budget ⟨fun i => z.z i * W,fun i hi =>
    ⟨mul_nonneg (z.bound i hi).1 hW,mul_le_mul_of_nonneg_right (z.bound i hi).2 hW⟩,?_⟩
  intro i hi j hj he
  have hh := mul_le_mul_of_nonneg_right (z.arc i hi j hj he) hW
  linarith [weighted_le (S := S) hy hW he]

/-- A potential need only pay for the missing part of the clearance. -/
theorem clearance {W : ℝ} (hy : X.Fits y H)
    (p : Potential X y A (weight X y S W) B) :
    ∃ z : ι → ℝ, (∀ i ∈ A, 0 ≤ z i ∧ z i + X.height i ≤ H+B) ∧
      ∀ i ∈ A, ∀ j ∈ A, Arc X y i j →
        z i + X.height i + W * change S i j ≤ z j := by
  refine ⟨fun i => y i + p.z i,fun i hi => ⟨add_nonneg (hy.bottom i) (p.bound i hi).1,?_⟩,?_⟩
  · linarith [hy.top i,(p.bound i hi).2]
  · intro i hi j hj he
    have hh := p.arc i hi j hj he
    have hl := le_max_right (0:ℝ) (W * change S i j - gap X y i j)
    unfold weight at hh
    unfold gap at hh hl
    dsimp only
    linarith

end
end DSA.Batch.Change
