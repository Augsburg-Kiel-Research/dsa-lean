/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupRamPrice

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {m n v : Mem} {I : Words}
    {s B i j k l a d r H w : ℕ} {R N : ℕ} {tag : ι ↪ ℕ} {xs rs : List ι}
    {P Q P' Q' : ℕ → Prop} {α β p : ℚ}
open DSA.Machine.Boxing (Item Entry item)
open DSA.Machine.Boxing.Outer (Answer combine)
open DSA.Machine.Tiny.Forest (answer)
variable {Y Z : Answer} {gs : List (List ι)} {f : ι → ℕ}

theorem numbers_cat (gs hs : List (List ι)) (r : ℕ) :
    Cohort.numbers (gs++hs) r = Cohort.numbers gs r ++ Cohort.numbers hs (r+gs.length) := by
  induction gs generalizing r with
  | nil => simp [Cohort.numbers]
  | cons g gs ih =>
    rw [List.cons_append,Cohort.numbers,Cohort.numbers,ih,List.append_assoc,List.length_cons]
    rw [show r+1+gs.length = r+(gs.length+1) by omega]

theorem numbers_shift (gs : List (List ι)) (r k : ℕ) :
    Cohort.numbers gs (k+r) = (Cohort.numbers gs r).map (fun i => k+i) := by
  induction gs generalizing r with
  | nil => simp [Cohort.numbers]
  | cons g gs ih =>
    simp only [Cohort.numbers,List.map_append,List.map_replicate,add_assoc,ih]

theorem numbers_map {γ : Type} (gs : List (List ι)) (r : ℕ) (u : ι → γ) :
    Cohort.numbers (gs.map (List.map u)) r = Cohort.numbers gs r := by
  induction gs generalizing r with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons,Cohort.numbers,List.length_map,ih]

theorem numbers_upper (gs : List (List ι)) (r : ℕ) :
    ∀ i ∈ Cohort.numbers gs r, i < r+gs.length := by
  induction gs generalizing r with
  | nil => simp [Cohort.numbers]
  | cons g gs ih =>
    intro i hi
    rw [Cohort.numbers,List.mem_append] at hi
    rw [List.length_cons]
    rcases hi with hi|hi
    · have := List.eq_of_mem_replicate hi
      omega
    · have := ih (r+1) i hi
      omega

def Strip (m : Mem) (d : ℕ) (l : List ℕ) :=
  ∀ i (hi : i < l.length), m (loc d i) = l[i]

def markers (Y : Answer) := Y.1.map (fun x => x.1.2)
def placement (Y : Answer) := Y.1.map Prod.snd
def members (Y : Answer) := Y.2.flatten.map Prod.snd
def numberOf (Y : Answer) := Cohort.numbers Y.2 0

structure Journal (Y : Answer) (m : Mem) : Prop where
  residual : m 54 = Y.1.length
  groups : m 55 = Y.2.length
  total : m 56 = Y.2.flatten.length
  first : Strip m 27 (markers Y)
  second : Strip m 28 (placement Y)
  third : Strip m 29 (members Y)
  fourth : Strip m 30 (numberOf Y)

theorem markers_cat (Y Z : Answer) : markers (combine Y Z) = markers Y ++ markers Z := by
  simp [markers,combine]

theorem placement_cat (Y Z : Answer) : placement (combine Y Z) = placement Y ++ placement Z := by
  simp [placement,combine]

theorem members_cat (Y Z : Answer) : members (combine Y Z) = members Y ++ members Z := by
  simp [members,combine]

theorem number_cat (Y Z : Answer) : numberOf (combine Y Z) =
    numberOf Y ++ (numberOf Z).map (fun i => Y.2.length+i) := by
  unfold numberOf combine
  simp only [numbers_cat,zero_add]
  rw [← numbers_shift,add_zero]

theorem Journal.zero (h : m 54 = 0) (h' : m 55 = 0) (h'' : m 56 = 0) :
    Journal ([],[]) m :=
  ⟨h,h',h'',by simp [Strip,markers],by simp [Strip,placement],by simp [Strip,members],
    by simp [Strip,numberOf,Cohort.numbers]⟩

end DSA.RAM.Grouping
