/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchSearch
public import DSA.SweepReadback

@[expose] public section

namespace DSA.Batch.Code
open Machine

/-! A sweep with no shared destinations. A position code c represents
the fixed interval with bottom g c and the original object height.
Only the bottoms are constrained to lie on the grid. -/

open SweepTape

abbrev Line := List (ℕ × ℕ)
abbrev Answer := ℕ × Line

def slot (g : ℚ) (c : ℕ) := g * c

def menu (g : ℚ) (C : ℕ) (r : Row) (c : ℕ) : Place :=
  (c,decide (slot g c + r.2.2 ≤ slot g C),slot g c,slot g c + r.2.2,0)

def pack (g : ℚ) (C : ℕ) (u : Row × ℕ) : Bundle :=
  ((u.2,u.1),(List.range (C+1)).map (menu g C u.1))

def problem (g : ℚ) (rs : List Row) (pad C : ℕ) : Raw :=
  ((pad,[]),rs.zipIdx.map (pack g C))

def one (g : ℚ) (rs : List Row) (pad C : ℕ) :=
  evaluate (problem g rs pad C)

def height (g : ℚ) (w : Answer) := slot g w.1
def read (g : ℚ) (w : Answer) (i : ℕ) := slot g ((w.2.lookup i).getD 0)

variable {n C pad K : ℕ} (X : Instance (Fin n)) {g : ℚ} (hg : 0 < g)

def layout (C : ℕ) : Sweep.Layout (Fin n) 0 where
  height := slot g C
  height_nonneg := mul_nonneg hg.le (Nat.cast_nonneg _)
  cells := Fin.elim0
  budget := Fin.elim0
  budget_nonneg := fun d => Fin.elim0 d
  choice i c := .fixed ⟨slot g c,slot g c + X.height i⟩
  eligible _ _ := true

theorem legal (i : Fin n) (c : ℕ) :
    (layout X hg C).Legal X i c ↔ slot g c + X.height i ≤ slot g C := by
  have hh : 0 ≤ slot g c := mul_nonneg hg.le (Nat.cast_nonneg _)
  simp [layout,Sweep.Layout.Legal,Sweep.Layout.span,hh]

theorem compatible (i : Fin n) (c : ℕ) (j : Fin n) (b : ℕ) :
    (layout X hg C).Compatible i c j b ↔
      slot g c + X.height i ≤ slot g b ∨ slot g b + X.height j ≤ slot g c := by
  simp [layout,Sweep.Layout.Compatible,Sweep.Layout.span,Sweep.Placement.dest]

theorem admissible {x : Fin n → ℕ} :
    (layout X hg C).Admissible X C x ↔
      X.Fits (fun i => (slot g (x i) : ℝ)) (slot g C) := by
  constructor
  · intro h
    refine ⟨by exact_mod_cast (layout X hg C).height_nonneg,?_,?_,?_⟩
    · intro i
      exact_mod_cast (show 0 ≤ slot g (x i) from mul_nonneg hg.le (Nat.cast_nonneg _))
    · intro i
      exact_mod_cast (legal X hg i _).mp (h.legal i).2
    intro i j hn ht
    exact_mod_cast (compatible X hg i _ j _).mp (h.pairs i j hn ht)
  intro h
  refine ⟨?_,?_,fun _ d => Fin.elim0 d⟩
  · intro i
    have hh : slot g (x i) + X.height i ≤ slot g C := by exact_mod_cast h.top i
    refine ⟨?_,(legal X hg _ _).mpr hh⟩
    have hl := (le_add_of_nonneg_right (X.pos i).le).trans hh
    exact_mod_cast le_of_mul_le_mul_left hl hg
  intro i j hn ht
  apply (compatible X hg i _ j _).mpr
  exact_mod_cast h.sep i j hn ht

theorem pack_eq (i : Fin n) (C : ℕ) :
    pack g C ((X.start i,X.stop i,X.height i),i.val) = bundle X (layout X hg C) C i := by
  unfold pack bundle candidates
  rw [List.map_map]
  refine Prod.ext rfl (List.map_congr_left ?_)
  intro c hc
  have hh : c ≤ C := Nat.le_of_lt_succ (List.mem_range.mp hc)
  simp only [Function.comp_apply,entry,menu,
    layout,Sweep.Layout.span,dest,Sweep.Placement.dest]
  simp [hh,Sweep.Layout.Legal,Sweep.Layout.span,show 0 ≤ slot g c from
    mul_nonneg hg.le (Nat.cast_nonneg _)]

theorem problem_eq (C pad : ℕ) :
    problem g (rows X) pad C = raw X (layout X hg C) C pad (List.finRange n) := by
  have he : (rows X).zipIdx = (List.finRange n).map
      (fun i => ((X.start i,X.stop i,X.height i),i.val)) := by
    apply List.ext_getElem (by simp [rows])
    intro i hi hj
    simp [rows]
  unfold problem raw
  rw [he,List.map_map]
  exact Prod.ext rfl (List.map_congr_left fun i _ => pack_eq X hg i C)

include hg

theorem one_iff (hk : ∀ t, (X.live t).card ≤ K) (hp : (C+1)^K ≤ pad) :
    (one g (rows X) pad C).isEmpty = false ↔
    ∃ x : Fin n → ℕ, X.Fits (fun i => (slot g (x i) : ℝ)) (slot g C) := by
  have he := evaluate_accepts X (layout X hg C) C (List.nodup_finRange n)
    (fun _ => List.mem_finRange _) hk hp
  simp only [admissible] at he
  rw [one,problem_eq X hg,← he]
  cases evaluate _ <;> simp

theorem one_sound {w : Line} (hk : ∀ t, (X.live t).card ≤ K) (hp : (C+1)^K ≤ pad)
    (hw : (one g (rows X) pad C).head? = some w) :
    X.Fits (fun i => (read g (C,w) i.val : ℝ)) (slot g C) := by
  rw [one,problem_eq X hg,evaluate_eq X _ _ (List.nodup_finRange n) hk hp] at hw
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hw
  have hv := ((layout X hg C).feasible_iff_admissible X C x (List.nodup_finRange _)
    (fun _ => List.mem_finRange _)).mp (Sweep.assign_sound _ _ _ hx)
  have he (i : Fin n) : i ∈ (X.arrivals (List.finRange n)).reverse :=
    List.mem_reverse.mpr (X.mem_arrivals.mpr (List.mem_finRange _))
  simp only [read,lookup_index x (he _),Option.getD_some]
  exact (admissible X hg).mp hv

end DSA.Batch.Code
