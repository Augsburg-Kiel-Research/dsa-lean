/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupHullWrite
public import DSA.GroupCohortRAMAuxMultiHullSpec

@[expose] public section

namespace DSA.RAM.UnitHeap.Multi.Hull
open Exact Exact.Term Box
open scoped DSA.RAM.Block
variable {B a b n k j d i y x W z N : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {X : Instance ℕ} {l r : ℕ → ℕ}
   {ps : Fast.Located ℕ} {q : ℕ → ℕ}

structure Job where
  id : ℕ
  group : ℕ
  row : ℕ

def Job.triple (p : Job) := [p.id,p.group+1,p.row]

def jobs : ℕ → Fast.Located ℕ → List Job
  | _, [] => []
  | a, g::gs => (g.map fun p => Job.mk p.1 a p.2) ++ jobs (a+1) gs

def stream := jobs 0

theorem code (a : ℕ) (ps : Fast.Located ℕ) :
    (jobs a ps).flatMap Job.triple = unitCode (a+1) ps := by
  induction ps generalizing a with
  | nil => rfl
  | cons g gs ih => simp [jobs,unitCode,ih,List.flatMap_map,Job.triple]

theorem ids (a : ℕ) (ps : Fast.Located ℕ) :
    (jobs a ps).map Job.id = (Fast.groups ps).flatten := by
  induction ps generalizing a with
  | nil => rfl
  | cons g gs ih => simp [jobs,Fast.groups,List.map_map,Function.comp_def,ih]

theorem member (a : ℕ) (ps : Fast.Located ℕ) (p : Job) :
    p ∈ jobs a ps ↔ ∃ j, ∃ h : j < ps.length, p.group = a+j ∧ (p.id,p.row) ∈ ps[j] := by
  induction ps generalizing a with
  | nil => simp [jobs]
  | cons g gs ih =>
    rw [jobs,List.mem_append,ih]
    constructor
    · rintro (hl|⟨j,hj,hg,hm⟩)
      · obtain ⟨⟨x,y⟩,hp,rfl⟩ := List.mem_map.mp hl
        exact ⟨0,by simp,rfl,hp⟩
      · exact ⟨j+1,by simpa,by omega,hm⟩
    · rintro ⟨j,hj,he,hm⟩
      cases j with
      | zero =>
        left
        refine List.mem_map.mpr ⟨(p.id,p.row),hm,?_⟩
        simp at he
        rw [← he]
      | succ j => exact Or.inr ⟨j,by simpa using hj,by omega,hm⟩

theorem in_stream (p : Job) : p ∈ stream ps ↔
    ∃ h : p.group < ps.length, (p.id,p.row) ∈ ps[p.group] := by
  rw [stream,member]
  simp

theorem groups_short (h : ∀ g ∈ Fast.groups ps, g ≠ []) :
    ps.length ≤ (Fast.groups ps).flatten.length := by
  induction ps with
  | nil => simp
  | cons g gs ih =>
    have hh := h (g.map Prod.fst) (by simp [Fast.groups])
    have hv := ih (fun l hl => h _ (by simp [Fast.groups] at hl ⊢;tauto))
    have := List.length_pos_iff.mpr hh
    simp only [Fast.groups,List.map_cons,List.flatten_cons,List.length_append,
      List.length_cons,List.length_map] at *
    omega

structure Catalog (B W n : ℕ) (X : Instance ℕ) (l r : ℕ → ℕ)
    (xs : List ℕ) (ps : Fast.Located ℕ) (m : Mem) : Prop
    extends UnitHeap.Input B W n X l r m where
  code : Vector m 135 ((stream ps).flatMap Job.triple)
  cardinal : m 136 = ps.length
  perm : ((stream ps).map Job.id).Perm xs
  nodup : xs.Nodup
  labelsOK : Labels n xs
  rowBound : ∀ p ∈ stream ps, p.row ≤ B
  nonempty : ∀ g ∈ Fast.groups ps, g ≠ []

theorem catalog (h : Grouped B W n b X l r xs ps m) : Catalog B W n X l r xs ps m := by
  refine ⟨h.toInput,by rw [stream,code];exact h.code,h.countGroups,
    by rw [stream,ids];exact h.perm,h.nodup,h.labelsOK,?_,h.nonempty⟩
  intro p hp
  obtain ⟨hi,hm⟩ := (in_stream p).mp hp
  exact ((h.located _ (List.getElem_mem hi)).1 _ hm).le.trans (h.bound.trans h.space)

variable {S : ℕ → Prop}
theorem Catalog.keep (h : Catalog B W n X l r xs ps m) (hg : Grew S m t k)
    (hs : ∀ i, 128 ≤ i → i ≤ 136 → ¬ S i) :
    Catalog B W n X l r xs ps t :=
  ⟨h.toInput.preserve hg (fun i hi hj => hs i hi (by omega)),
    hg.vector h.code (hs _ (by decide) (by decide)),
    (hg.vars _ (by decide) (hs _ (by decide) (by decide))).trans h.cardinal,
    h.perm,h.nodup,h.labelsOK,h.rowBound,h.nonempty⟩

theorem Catalog.id_lt (h : Catalog B W n X l r xs ps m) (p : Job) (hp : p ∈ stream ps) :
    p.id < n := h.labelsOK _ (h.perm.mem_iff.mp (List.mem_map_of_mem hp))

theorem Catalog.short (h : Catalog B W n X l r xs ps m) :
    (stream ps).length ≤ n := by
  have hh : xs.toFinset ⊆ Finset.range n := by
    intro i hi
    exact Finset.mem_range.mpr (h.labelsOK _ (List.mem_toFinset.mp hi))
  have := Finset.card_le_card hh
  rw [List.toFinset_card_of_nodup h.nodup,Finset.card_range] at this
  simpa using h.perm.length_eq.le.trans this

theorem Catalog.groups (h : Catalog B W n X l r xs ps m) : ps.length ≤ n := by
  have hh := groups_short h.nonempty
  rw [← ids 0,List.length_map] at hh
  exact hh.trans h.short


end DSA.RAM.UnitHeap.Multi.Hull
