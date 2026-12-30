/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Parameters
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Option

@[expose] public section

/-!
# Numbering all the address options

The order starts with overflow, then the grid cells by level and
position, then every pair of finest cuts in lexicographic order.
This can be generated with natural-number ranges on the machine.
-/
namespace DSA.Menu
open Parameters

abbrev Cell (D : ℕ) := Σ j : Fin (D+2), Fin (count (base D) j.val)
abbrev Shared (D : ℕ) := Option (Cell D)
abbrev Cut (D : ℕ) := Fin (count (base D) (D+1) + 1)
abbrev Fixed (D : ℕ) := Cut D × Cut D
abbrev Choice (D : ℕ) := Shared D ⊕ Fixed D

def cells (D : ℕ) : List (Shared D) :=
  none :: (List.finRange (D+2)).flatMap fun j =>
    (List.finRange (count (base D) j.val)).map fun i => some ⟨j,i⟩

def cuts (D : ℕ) : List (Fixed D) :=
  let l := List.finRange (count (base D) (D+1)+1)
  l.flatMap fun i => l.map fun j => (i,j)

def all (D : ℕ) : List (Choice D) := (cells D).map Sum.inl ++ (cuts D).map Sum.inr

theorem cells_nodup (D : ℕ) : (cells D).Nodup := by
  refine List.nodup_cons.mpr ⟨by simp, List.nodup_flatMap.mpr ⟨?_,?_⟩⟩
  · intro j _
    apply List.Nodup.map _ (List.nodup_finRange _)
    intro i k he
    simpa using he
  · apply (List.nodup_finRange _).imp
    intro i j h
    apply List.disjoint_left.mpr
    intro a hi hj
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨v,_,he⟩ := List.mem_map.mp hj
    exact h (congrArg Sigma.fst (Option.some.inj he.symm))

theorem cuts_nodup (D : ℕ) : (cuts D).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · exact fun _ _ => List.Nodup.map (fun _ _ he => congrArg Prod.snd he) (List.nodup_finRange _)
  · apply (List.nodup_finRange _).imp
    intro i j h
    apply List.disjoint_left.mpr
    intro a hi hj
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨v,_,he⟩ := List.mem_map.mp hj
    exact h (congrArg Prod.fst he.symm)

theorem all_nodup (D : ℕ) : (all D).Nodup :=
  List.nodup_append.mpr ⟨(cells_nodup D).map Sum.inl_injective,
    (cuts_nodup D).map Sum.inr_injective,by simp⟩

theorem mem_cells {D : ℕ} (x : Shared D) : x ∈ cells D := by
  rcases x with _|⟨j,i⟩
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j,List.mem_finRange _,
      List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩)

theorem mem_cuts {D : ℕ} (x : Fixed D) : x ∈ cuts D :=
  List.mem_flatMap.mpr ⟨x.1,List.mem_finRange _,List.mem_map.mpr ⟨x.2,List.mem_finRange _,rfl⟩⟩

theorem mem_all {D : ℕ} (x : Choice D) : x ∈ all D := by
  cases x with
  | inl c => exact List.mem_append_left _ (List.mem_map_of_mem (mem_cells c))
  | inr u => exact List.mem_append_right _ (List.mem_map_of_mem (mem_cuts u))

variable {α : Type} [Fintype α] (l : List α) (hn : l.Nodup) (ha : ∀ i, i ∈ l)

include hn ha in
theorem size : l.length = Fintype.card α := by
  classical
  have he : l.toFinset = Finset.univ := by ext; simp [ha]
  rw [← List.toFinset_card_of_nodup hn,he,Finset.card_univ]

noncomputable def index (hn : l.Nodup) (ha : ∀ i, i ∈ l) : α ≃ Fin (Fintype.card α) :=
  (Equiv.ofBijective l.get ⟨List.nodup_iff_injective_get.mp hn,
    fun x => List.mem_iff_get.mp (ha x)⟩).symm.trans (finCongr (size l hn ha))

theorem get_index (i : ℕ) (hi : i < l.length) :
    index l hn ha l[i] = ⟨i,by rw [← size l hn ha]; exact hi⟩ := by
  apply (index l hn ha).symm.injective
  rw [Equiv.symm_apply_apply]
  rfl

noncomputable def number (D : ℕ) := index (cells D) (cells_nodup D) mem_cells
noncomputable def option (D : ℕ) := index (all D) (all_nodup D) mem_all

end DSA.Menu
