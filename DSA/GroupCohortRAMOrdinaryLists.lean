/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMOrdinaryCompile
public import DSA.GroupCohortRAMOrdinaryBalance

@[expose] public section

namespace DSA.RAM.Grouping.Catalogue
open Exact Exact.Term
open scoped DSA.RAM.Block

open DSA.Box DSA.Box.Ordinary DSA.Machine.Tiny Finset

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {τ : ℚ}
    {J S : Finset ι} {xs : List ι} {gs : List (List ι)}
    {P : Plan X τ J S (labels gs)} {tag : ι ↪ ℕ}
    {B s w h n i k : ℕ} {m t : Mem}



def listing (P : Plan X τ J S (labels gs)) :=
  gs.flatten.attachWith (· ∈ J \ S) (fun _ hi =>
    (family_mem P.family) ▸ List.mem_toFinset.mpr hi)

theorem listing_map (P : Plan X τ J S (labels gs)) :
    (listing P).map Subtype.val = gs.flatten := List.attachWith_map_subtype_val _

theorem listing_mem (P : Plan X τ J S (labels gs)) (i : ↥(J \ S)) : i ∈ listing P := by
  have hh : i.val ∈ gs.flatten := List.mem_toFinset.mp
    (by rw [family_mem P.family];exact i.property)
  rw [← listing_map P] at hh
  obtain ⟨j,hj,he⟩ := List.mem_map.mp hh
  exact (Subtype.ext he : j = i) ▸ hj

theorem member {g : List ι} (h : g ∈ gs) : g.toFinset ∈ labels gs :=
  mem_image_of_mem _ (List.mem_toFinset.mpr h)

theorem nonempty (P : Plan X τ J S (labels gs)) {g : List ι} (h : g ∈ gs) : g ≠ [] := by
  obtain ⟨i,hi⟩ := P.family.nonempty _ (member h)
  exact List.ne_nil_of_mem (List.mem_toFinset.mp hi)

theorem number_limit (P : Plan X τ J S (labels gs)) : gs.length ≤ gs.flatten.length := by
  have hh := fun g (hg : g ∈ gs) => List.length_pos_iff.mpr (nonempty P hg)
  clear P
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have := hh g List.mem_cons_self
    have := ih (fun i hi => hh _ (List.mem_cons_of_mem _ hi))
    simp only [List.length_cons,List.flatten_cons,List.length_append]
    omega

theorem no_repeats (P : Plan X τ J S (labels gs)) (h : gs.flatten.Nodup) :
    (gs.map List.toFinset).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  apply (List.nodup_flatten.mp h).2.imp_of_mem
  intro a b ha _ hd he
  obtain ⟨i,hi⟩ := P.family.nonempty _ (member ha)
  exact List.disjoint_left.mp hd (List.mem_toFinset.mp hi)
    (List.mem_toFinset.mp ((he : a.toFinset = b.toFinset) ▸ hi))

def ordinal (gs : List (List ι)) (C : ↥(labels gs)) := (gs.map List.toFinset).idxOf C.val

theorem ordinal_lt (gs : List (List ι)) (C : ↥(labels gs)) : ordinal gs C < gs.length := by
  obtain ⟨g,hg,he⟩ := mem_image.mp C.property
  have ht := List.idxOf_lt_length_iff.mpr
    (List.mem_map.mpr ⟨g,List.mem_toFinset.mp hg,he⟩ :
      C.val ∈ gs.map List.toFinset)
  simpa only [List.length_map,ordinal] using ht

theorem ordinal_get (gs : List (List ι)) (C : ↥(labels gs)) :
    (gs[ordinal gs C]'(ordinal_lt gs C)).toFinset = C.val := by
  have hh : ordinal gs C < (gs.map List.toFinset).length := by
    rw [List.length_map];exact ordinal_lt gs C
  have he : (gs.map List.toFinset)[ordinal gs C] = C.val := List.getElem_idxOf hh
  rw [List.getElem_map] at he
  exact he

theorem ordinal_inj (gs : List (List ι)) : Function.Injective (ordinal gs) := by
  intro C U he
  apply Subtype.ext
  rw [← ordinal_get gs C,← ordinal_get gs U]
  congr 2

noncomputable def number (P : Plan X τ J S (labels gs)) (i : ι) :=
  if hi : i ∈ J \ S then ordinal gs (P.owner ⟨i,hi⟩) else 0

theorem number_owner (P : Plan X τ J S (labels gs)) (i : ↥(J \ S)) :
    number P i.val = ordinal gs (P.owner i) := by simp [number,i.property]

def Nums (f : ι → ℕ) (gs : List (List ι)) (k : ℕ) :=
  ∀ j (hj : j < gs.length), ∀ i ∈ gs[j], f i = k+j

theorem number_eq (P : Plan X τ J S (labels gs)) (hn : gs.flatten.Nodup) :
    Nums (number P) gs 0 := by
  intro j hj i hi
  let C : ↥(labels gs) := ⟨gs[j].toFinset,member (List.getElem_mem _)⟩
  have h₁ : i ∈ C.val := List.mem_toFinset.mpr hi
  let a : ↥(J \ S) := ⟨i,P.family.mem C.property h₁⟩
  have he := (P.owner_eq a C).mpr h₁
  change number P a.val = _
  rw [number_owner,he,zero_add]
  have hx := (no_repeats P hn).idxOf_getElem j (by simpa using hj)
  rw [List.getElem_map] at hx
  exact hx

omit [DecidableEq ι] in
theorem Nums.tail {f : ι → ℕ} {g : List ι} (h : Nums f (g::gs) k) : Nums f gs (k+1) := by
  intro j hj i hi
  exact (h (j+1) (Nat.succ_lt_succ hj) i hi).trans (by omega)

omit [DecidableEq ι] in
theorem Nums.map {f : ι → ℕ} (h : Nums f gs k) :
    gs.flatten.map f = Cohort.numbers gs k := by
  induction gs generalizing k with
  | nil => rfl
  | cons g gs ih =>
    rw [List.flatten_cons,List.map_append,ih h.tail,Cohort.numbers]
    have he : g.map f = g.map (fun _ => k) :=
      List.map_congr_left (fun i hi => h 0 (Nat.succ_pos _) i hi)
    rw [he,List.map_const']

omit [DecidableEq ι] in
theorem Nums.order {f : ι → ℕ} (h : Nums f gs k)
    (ho : ∀ g ∈ gs, g.Pairwise (fun i j => tag i < tag j)) :
    gs.flatten.Pairwise (fun i j => f i < f j ∨ (f i = f j ∧ tag i < tag j)) := by
  rw [List.pairwise_flatten]
  constructor
  · intro g hg
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hg
    exact (ho _ (List.getElem_mem hj)).imp_of_mem
      (fun hi hl ht => .inr ⟨(h j hj _ hi).trans (h j hj _ hl).symm,ht⟩)
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij a ha b hb
  exact .inl ((h i hi _ ha).trans_lt ((Nat.add_lt_add_left hij _).trans_eq (h j hj _ hb).symm))

end DSA.RAM.Grouping.Catalogue
