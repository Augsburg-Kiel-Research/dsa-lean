/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueWindows

@[expose] public section

/-!
# Coloring the requests removed at one stage

The machine works with the original tagged records. Restrict its
correctness theorem to the subtype occurring in the current call.
-/

namespace DSA.Queue.Layer
open Machine.Boxing Finset

def Tagged (xs : Chain) := ∀ i ∈ xs, ∀ j ∈ xs, i.2 = j.2 → i = j

def Positive (xs : Chain) := ∀ i ∈ xs, 0 < size i

variable {xs ys : Chain} {N : ℕ}

theorem Tagged.sub (h : Tagged xs) (hs : ys ⊆ xs) : Tagged ys :=
  fun i hi j hj => h i (hs hi) j (hs hj)

theorem Positive.sub (h : Positive xs) (hs : ys ⊆ xs) : Positive ys := fun i hi => h i (hs hi)

def model (hs : Sound xs) (hp : Positive xs) : Instance {i : Item // i ∈ xs} where
  start i := start i.val
  stop i := stop i.val
  height i := size i.val
  valid i := hs _ i.property
  pos i := hp _ i.property

def tag (ht : Tagged xs) : {i : Item // i ∈ xs} ↪ ℕ where
  toFun i := i.val.2
  inj' := fun i j h => Subtype.ext (ht _ i.property _ j.property h)

def row (xs : Chain) (i : Item) := read (draw ([],xs)) i

structure Proper (xs : Chain) (N : ℕ) (f : Item → ℕ) : Prop where
  bound : ∀ i ∈ xs, f i < N
  sep : ∀ i ∈ xs, ∀ j ∈ xs, Touch i j → f i = f j → i = j

theorem row_ok (hs : Sound xs) (hp : Positive xs) (ht : Tagged xs) (hc : Cap xs N) :
    Proper xs N (row xs) := by
  let X := model hs hp
  let t := tag ht
  have he : xs.attach.map (item X t) = xs := by
    change xs.attach.map Subtype.val = xs
    ext; simp; exact List.mem_of_getElem?
  have bound (u : ℚ) : (Box.here X xs.attach.toFinset u).card ≤ N := by
    let B := Box.here X xs.attach.toFinset u
    have hh : B.image Subtype.val ⊆ live xs u := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact mem_live.mpr ⟨j.property,(mem_filter.mp hj).2⟩
    rw [← card_image_of_injective B Subtype.val_injective]
    exact (card_le_card hh).trans (hc _)
  have hg := Box.Algorithm.color_spec ∅ bound
  have hd := draw_spec X t xs.attach []
  rw [he,List.toFinset_nil] at hd
  have hr (i : Item) (hi : i ∈ xs) :
      row xs i = Box.Algorithm.color X ∅ xs.attach ⟨i,hi⟩ :=
    read_spec hd (i := ⟨i,hi⟩) (List.mem_attach _ _)
  have ha (i : Item) (hi : i ∈ xs) : (⟨i,hi⟩ : {j // j ∈ xs}) ∈ xs.attach.toFinset :=
    List.mem_toFinset.mpr (List.mem_attach _ _)
  constructor
  · intro i hi
    rw [hr i hi]
    simpa using hg.bound _ (ha i hi)
  · intro i hi j hj hm h
    rw [hr i hi,hr j hj] at h
    by_contra hn
    exact hg.sep _ (ha i hi) _ (ha j hj)
      (fun he => hn (congrArg Subtype.val he)) hm h

def paint (P : Plan) (xs : Chain) := row (lengthy P xs)

theorem paint_ok (P : Plan) (hs : Sound xs) (hp : Positive xs) (ht : Tagged xs) :
    Proper (lengthy P xs) (2*r P) (paint P xs) :=
  row_ok (hs.sub (lengthy_sub _ _).subset) (hp.sub (lengthy_sub _ _).subset)
    (ht.sub (lengthy_sub _ _).subset) (lengthy_cap P xs)

end DSA.Queue.Layer
