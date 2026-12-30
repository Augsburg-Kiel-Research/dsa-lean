/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMPlacement

@[expose] public section

namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

open Box (budget levels)
open Box.Fast (capacity split Invariant SplitSpec)
open Box.Algorithm (Output)
variable {M d : ℕ} {u' v w : Output ℕ} {f' : ℕ → ℕ} {A : Finset ℕ}
variable {T' : Task}

open Box.Algorithm (Works empty sibling combineRows)
variable {F : Task}

open Box.Fast (width rowCount Located groups LocatedCorrect)


variable {ps qs : Located ℕ}

theorem groups_nonempty (h : Box.UnitBoxes X b s xs (groups ps)) :
    ∀ g ∈ ps, g ≠ [] := by
  intro g hg he
  exact (h.room _ (List.mem_map.mpr ⟨_,hg,rfl⟩)).1 (by rw [he];rfl)

theorem groups_lengths (h : Box.UnitBoxes X b s xs (groups ps)) : ps.length ≤ xs.length := by
  have he := h.perm.length_eq
  rw [← he]
  have hn := groups_nonempty h
  clear h he
  induction ps with
  | nil => simp
  | cons g ps ih =>
    have hp := List.length_pos_iff.mpr (hn _ List.mem_cons_self)
    have hh := ih (fun i hi => hn i (List.mem_cons_of_mem _ hi))
    change (g::ps).length ≤ (g.map Prod.fst ++ (groups ps).flatten).length
    rw [List.length_cons,List.length_append,List.length_map]
    omega

theorem code_size (a : ℕ) (ps : Located ℕ) :
    (unitCode a ps).length = 3*(groups ps).flatten.length := by
  induction ps generalizing a with
  | nil => rfl
  | cons g ps ih =>
    rw [unitCode,List.length_append,ih]
    simp [groups,mul_add,mul_comm]

theorem code_length (h : Box.UnitBoxes X b s xs (groups ps)) :
    (unitCode 1 ps).length = 3*xs.length := by
  rw [code_size,h.perm.length_eq]

theorem code_small (h : Box.UnitBoxes X b s xs (groups ps)) (hp : LocatedCorrect X b ps)
    (hl : Labels n xs) (hn : n ≤ B) (hb : b ≤ B) (hx : xs.length ≤ B) :
    ∀ i ∈ unitCode 1 ps, i ≤ B := by
  have ha := groups_lengths h
  have h₀ (g) (hg : g ∈ ps) (p) (hp' : p ∈ g) : p.1 ≤ B ∧ p.2 ≤ B := by
    have hh : p.1 ∈ (groups ps).flatten :=
      List.mem_flatten.mpr ⟨g.map Prod.fst,List.mem_map.mpr ⟨_,hg,rfl⟩,List.mem_map.mpr ⟨_,hp',rfl⟩⟩
    exact ⟨(hl _ (h.perm.mem_iff.mp hh)).le.trans hn,((hp g hg).1 p hp').le.trans hb⟩
  suffices hh : ∀ (qs : Located ℕ) a, (∀ g ∈ qs, g ∈ ps) → a+qs.length ≤ B+1 →
      ∀ i ∈ unitCode a qs, i ≤ B from hh ps 1 (fun _ h => h) (by omega)
  intro qs
  induction qs with
  | nil => simp [unitCode]
  | cons g qs ih =>
    intro d hg hd i hi
    rw [List.length_cons] at hd
    rw [unitCode] at hi
    rcases List.mem_append.mp hi with hi|hi
    · obtain ⟨p,hp',hi⟩ := List.mem_flatMap.mp hi
      have hh := h₀ _ (hg g List.mem_cons_self) _ hp'
      simp at hi
      omega
    · exact ih (d+1) (fun _ h => hg _ (List.mem_cons_of_mem _ h)) (by omega) i hi

def Renumbered (k : ℕ) (xs ys : List ℕ) :=
  xs.length = ys.length ∧
  ∀ i (hi : i < xs.length) (hj : i < ys.length),
    ys[i] = if i%3 = 1 then xs[i]+k else xs[i]

theorem Renumbered.cons (h : Renumbered k xs ys) (x y z : ℕ) :
    Renumbered k (x::y::z::xs) (x::(y+k)::z::ys) := by
  refine ⟨by simp [h.1],?_⟩
  rintro (_|_|_|i) hi hj
  · rfl
  · rfl
  · rfl
  · have hh := h.2 i (by simpa using hi) (by simpa using hj)
    simpa only [List.getElem_cons_succ,show (i+1+1+1)%3 = i%3 by omega] using hh

theorem renumber_code (k a : ℕ) (ps : Located ℕ) :
    Renumbered k (unitCode a ps) (unitCode (a+k) ps) := by
  induction ps generalizing a with
  | nil => exact ⟨rfl,by intro i hi;simp [unitCode] at hi⟩
  | cons g ps ih =>
    rw [unitCode,unitCode,show a+k+1=a+1+k by omega]
    induction g with
    | nil => exact ih (a+1)
    | cons p g hg => exact hg.cons _ _ _

end DSA.RAM.UnitHeap
