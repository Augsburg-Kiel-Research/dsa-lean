/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.UnitRAMCluster

@[expose] public section

/-!
# Grouping on distinct labels

The executable version uses the two cursors throughout. The equality
with the specification includes all member orderings and row offsets.
-/
namespace DSA.Box.Fast
open Finset Algorithm
variable {ι : Type} {X : Instance ι} {b s m n d R : ℕ} {u : ℚ} {ms : List ℚ}
    {xs ys zs : List ι}
variable [DecidableEq ι] {A : Finset ι} {c : ι → ℕ}

def splitFast (X : Instance ι) (b s : ℕ) (A : Finset ι) (c : ι → ℕ) (xs : List ι) : Node ι :=
  let ms := markers X A xs (median X xs)
  let p := hits X ms
  let g := (cluster X b s (levels (b*s*s)) ms (xs.filter p)).group
  ⟨ms,g,A ∪ g.residual.toFinset,extend X A c xs g.residual,xs.filter fun i => !p i⟩

theorem splitFast_eq (X : Instance ι) (b s : ℕ) (A : Finset ι) (c : ι → ℕ) (hd : xs.Nodup) :
    splitFast X b s A c xs = split X b s A c xs := by
  let ms := markers X A xs (median X xs)
  have he := (cluster_spec X b s (levels (b*s*s)) ms (hd.filter (hits X ms))).1
  unfold splitFast split
  dsimp only
  rw [he]

theorem collect_congr {f g : List ι → Plan ι}
    (h : ∀ ys, ys.Sublist xs → f ys = g ys) :
    collect X A c ms f n xs = collect X A c ms g n xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [collect,collect]
    dsimp only
    rw [h _ List.filter_sublist]
    congr 1
    exact ih fun ys hy => h ys (hy.trans List.filter_sublist)

def execute (X : Instance ι) (b s : ℕ) : ℕ → Finset ι → (ι → ℕ) → List ι → Plan ι
  | 0, _, c, _ | _, _, c, [] => blank c
  | d+1, A, c, j::ys =>
    let xs := j::ys
    let p := splitFast X b s A c xs
    let solve := execute X b s d p.carry p.color
    let q := collect X p.carry p.color p.marks solve (p.marks.length+1) p.rest
    top xs A p q

theorem execute_eq (X : Instance ι) (b s d : ℕ) (hd : xs.Nodup) :
    execute X b s d A c xs = run X b s d A c xs := by
  induction d generalizing A c xs with
  | zero => rfl
  | succ d ih =>
    cases xs with
    | nil => rfl
    | cons j ys =>
      rw [execute,run]
      dsimp only
      rw [splitFast_eq _ _ _ _ _ hd]
      congr 1
      apply collect_congr
      intro zs hz
      simp only [split] at hz
      exact ih (List.Nodup.sublist hz (hd.filter _))

def plan (X : Instance ι) (b s : ℕ) (xs : List ι) :=
  execute X b s xs.length.size ∅ (fun _ => 0) ((byStart X).sort xs)

theorem plan_eq (X : Instance ι) (b s : ℕ) (hd : xs.Nodup) :
    plan X b s xs = assign X b s xs :=
  execute_eq X b s _ (((byStart X).perm _).nodup_iff.mpr hd)

def locate (X : Instance ι) (b s : ℕ) (xs : List ι) :=
  let v := (plan X b s xs).out
  let aux := auxiliary X b v.2 (rowCount b s xs.length) v.1.residual
  placements b v.2 aux v.1.ordinary

theorem locate_spec (X : Instance ι) (hb : 0 < b) (hs : 0 < s) (hd : xs.Nodup) :
    UnitBoxes X b s xs (groups (locate X b s xs)) ∧ LocatedCorrect X b (locate X b s xs) ∧
    Safe X b s (budget (b*s*s)) (width b s xs.length) xs.length.size
      ∅ (fun _ => 0) xs (plan X b s xs) := by
  unfold locate
  rw [plan_eq _ _ _ hd]
  have h := unit_spec X hb hs xs
  exact ⟨h.1,h.2,assign_spec X hb hs xs⟩

end DSA.Box.Fast
