/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveRelease
public import DSA.ReserveEstimates

/-!
# Stability and the test for the band at the source

After a rank is processed, its active envelopes are earlier envelopes at
every subsequent stop. Every cell touching such an envelope keeps its index.
For the source of a request the test is determined before drawing. It uses
the least threshold among available atoms, provided no frozen atom has a
smaller index. The test dominates the actual charge when an available
atom attains the coarsest index.
-/

@[expose] public section

namespace DSA.Reserve

open Finset

variable {A K : Type*} {D : ℕ}

namespace Grid

variable {G : Grid A D}

abbrev Decision (G : Grid A D) := Option (Mask G × Fin (Draw.samples D))

def applyDecision (a : A → Status D) : Decision G → (A → Status D)
  | none => a
  | some (M,z) => resample a M z

def process (a : A → Status D) (moves : List (Decision G)) :=
  moves.foldl applyDecision a

def protects (x : A) : Decision G → Prop
  | none => True
  | some (M,_) => ∀ j, M.covered j x

theorem Coherent.processed {a : A → Status D} (h : G.Coherent a)
    (moves : List (Decision G)) : G.Coherent (process a moves) := by
  induction moves generalizing a with
  | nil => exact h
  | cons m tail ih =>
    rw [process, List.foldl_cons]
    apply ih
    cases m with
    | none => exact h
    | some p => exact h.step p.1 p.2

theorem keep (a : A → Status D) (m : Decision G) (x : A) (h : protects x m) :
    (applyDecision a m x).index = (a x).index := by
  cases m with
  | none => rfl
  | some p =>
    obtain ⟨M,z⟩ := p
    have hc := (M.high_iff (a x).index x).mpr (h _)
    exact (Status.index_frozen z (lt_of_lt_of_le hc (le_max_right _ _))).1

theorem stable (a : A → Status D) (moves : List (Decision G)) (x : A)
    (h : ∀ m ∈ moves, protects x m) :
    (process a moves x).index = (a x).index := by
  induction moves generalizing a with
  | nil => rfl
  | cons m tail ih =>
    have h₁ := keep a m x (h m List.mem_cons_self)
    exact (ih (applyDecision a m) (fun d hd => h d (List.mem_cons_of_mem _ hd))).trans h₁

/-- The entire cell of the original atom has the same index throughout.
Different later slots can use different sequences of decisions. -/
theorem Coherent.cell_stable {a : A → Status D} (ha : G.Coherent a)
    (moves : List (Decision G)) (x y : A)
    (h : ∀ m ∈ moves, protects x m) (hc : G.cell (a x).index x = G.cell (a x).index y) :
    (process a moves y).index = (a x).index := by
  have he := stable a moves x h
  have h' := (ha.processed moves).constant x y
  rw [he] at h'
  exact (h' hc).symm

end Grid

namespace Selection

variable [LinearOrder A] [Field K] [LinearOrder K]
  {R : Row A} (B : Selection R K D)

theorem protects_earlier {x : A} (hx : R.earlier x) (z : Fin (Draw.samples D)) :
    Grid.protects (G := R.grid D) x (some (B.mask,z)) := by
  intro j
  exact (B.covered j x).mpr (Or.inl ⟨x,hx,rfl⟩)

end Selection

namespace Band

def index (z : Fin (Draw.samples D)) : Point D → Fin D
  | .available u => Draw.draw z u
  | .frozen j => j

/-- Thresholds that occur on available points of an envelope. -/
def source (env : Finset A) (a : A → Point D) : Finset (Fin D) :=
  env.biUnion fun x => match a x with
    | .available u => {u}
    | .frozen _ => ∅

theorem mem_source (env : Finset A) (a : A → Point D) (u : Fin D) :
    u ∈ source env a ↔ ∃ x ∈ env, a x = .available u := by
  rw [source, mem_biUnion]
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  cases a x <;> simp [eq_comm]

/-- The exclusion of lower frozen indices is part of the pre-draw test. -/
def tested (env : Finset A) (a : A → Point D) (u : Fin D) : Prop :=
  u ∈ source env a ∧ ∀ x ∈ env, u ≤ (a x).level

/-- A coarsest index attained on a fresh draw. -/
def attained (env : Finset A) (a : A → Point D) (z : Fin (Draw.samples D)) (j : Fin D) :=
  (∃ i ∈ source env a, Draw.draw z i = j) ∧ ∀ x ∈ env, j ≤ index z (a x)

theorem test_unique {env : Finset A} {a : A → Point D} {u v : Fin D}
    (hu : tested env a u) (hv : tested env a v) : u = v := by
  obtain ⟨x,hx,hx'⟩ := (mem_source _ _ _).mp hu.1
  obtain ⟨y,hy,hy'⟩ := (mem_source _ _ _).mp hv.1
  have h₁ := hu.2 y hy
  have h₂ := hv.2 x hx
  rw [hy'] at h₁
  rw [hx'] at h₂
  exact le_antisymm h₁ h₂

/-- If the actual charge occurs then the pre-draw test exists and uses
exactly that coarsest index. -/
theorem captured {env : Finset A} {a : A → Point D}
    {z : Fin (Draw.samples D)} {j : Fin D} (hj : attained env a z j) :
    ∃ u, tested env a u ∧ Draw.draw z u = j := by
  obtain ⟨⟨i,hi,he⟩,hmin⟩ := hj
  let u := (source env a).min' ⟨i,hi⟩
  have hu : u ∈ source env a := min'_mem _ _
  have hui : u ≤ i := min'_le _ _ hi
  have huj : u ≤ j := hui.trans ((Draw.eligible z i).trans_eq he)
  obtain ⟨x,hx,hx'⟩ := (mem_source _ _ _).mp hu
  have h := hmin x hx
  rw [hx'] at h
  refine ⟨u,⟨hu,?_⟩,le_antisymm (((Draw.monotone z) hui).trans_eq he) h⟩
  intro y hy
  have h' := hmin y hy
  cases ha : a y with
  | available v =>
    exact min'_le _ v ((mem_source _ _ _).mpr ⟨y,hy,ha⟩)
  | frozen k =>
    rw [ha] at h'
    exact huj.trans h'

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [Field K] [IsStrictOrderedRing K] in
/-- A height can lie in only one open band. -/
theorem unique_index {lo hi : Fin D → K}
    (sep : ∀ i j, i < j → hi j ≤ lo i) (h : K) (i j : Fin D)
    (h₁ : lo i < h ∧ h < hi i) (h₂ : lo j < h ∧ h < hi j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (not_le.mpr (h₁.1.trans h₂.2) (sep _ _ hij))
  · exact hij
  · exact False.elim (not_le.mpr (h₂.1.trans h₁.2) (sep _ _ hij))

/-- The particular piece used for an own-draw band test. -/
def piece {G : Type*} (g : G) (h : K) (u : Fin D) (lo hi : Fin D → K) :
    Fixing.Piece G (Fin (Draw.samples D)) K where
  group := g
  weight := h
  accept z := decide (lo (Draw.draw z u) < h ∧ h < hi (Draw.draw z u))
  upper := rate u

theorem piece_valid {G : Type*} (g : G) {h : K} (hn : 0 ≤ h) (u : Fin D)
    {lo hi : Fin D → K} (sep : ∀ i j, i < j → hi j ≤ lo i) :
    (piece g h u lo hi).Valid := by
  refine ⟨hn,?_⟩
  simpa [piece] using Draw.band_le (K := K) u (fun j => lo j < h ∧ h < hi j)
    (unique_index sep h)

end Band

end DSA.Reserve
