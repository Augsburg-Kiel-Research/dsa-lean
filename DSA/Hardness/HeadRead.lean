/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.HeadTime

@[expose] public section

namespace DSA.Hardness.Head.Timed
open Finset Spacing

variable {h a D : ℕ} {y : Id h → ℕ} {ha : 0 < a}

/-- At any point of the integral packing, read the labels in order of
bottom address. We use this operator on the fixed jobs as well. -/
noncomputable def label (y : Id h → ℕ) (A : Finset (Id h)) (p : ℕ) :=
  tag (Function.invFunOn y (↑A) p)

noncomputable def read (y : Id h → ℕ) (A : Finset (Id h)) :=
  word (A.image y) (label y A)

theorem label_at {A : Finset (Id h)} (hi : Set.InjOn y ↑A) {j : Id h} (hj : j ∈ A) :
    label y A (y j) = tag j :=
  congrArg tag (hi.leftInvOn_invFunOn hj)

theorem read_eq {A : Finset (Id h)} (hi : Set.InjOn y ↑A)
    (f : ℕ → Job) (hf : ∀ j ∈ A, f (y j) = tag j) :
    read y A = word (A.image y) f := by
  refine List.map_congr_left ?_
  intro p hp
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ((mem_sort _).mp hp)
  exact (label_at hi hj).trans (hf j hj).symm

/-- Adding a live job only changes the label read at its own address. -/
theorem insert_label {A : Finset (Id h)} {j : Id h}
    (hi : Set.InjOn y ↑(Insert.insert j A))
    {f : ℕ → Job} (hf : ∀ k ∈ A, f (y k) = tag k) :
    ∀ k ∈ Insert.insert j A, (if y k = y j then tag j else f (y k)) = tag k := by
  intro k hk
  split
  · next he => exact congrArg tag (hi hk (mem_insert_self _ _) he).symm
  · next he => exact hf k ((mem_insert.mp hk).resolve_left (fun e => he (congrArg y e)))

def Placed (h a D : ℕ) (y : Id h → ℕ) : Prop :=
  (∀ j, y j + height a j ≤ peak h a + D) ∧
  ∀ t, ∀ i ∈ atTime h t, ∀ j ∈ atTime h t, i ≠ j →
    Separate (y i) (height a i) (y j) (height a j)

theorem placed (hy : (input h ha).Fits (fun j => (y j : ℝ)) ((peak h a+D : ℕ) : ℝ)) :
    Placed h a D y := by
  constructor
  · intro j
    have := hy.top j
    rw [integral h ha j, Rat.cast_natCast] at this
    exact_mod_cast this
  · intro t i hi j hj hne
    rw [← live_eq h ha, Instance.mem_live] at hi hj
    have he := hy.sep i j hne ((input h ha).meet_of_active hi hj)
    rw [integral h ha i, integral h ha j, Rat.cast_natCast, Rat.cast_natCast] at he
    unfold Separate
    exact_mod_cast he

theorem Placed.inj (hy : Placed h a D y) (ha : 0 < a) (t : ℕ) :
    Set.InjOn y ↑(atTime h t) := by
  intro i hi j hj he
  by_contra hn
  have hp : 0 < height a i := Nat.mul_pos (sizes i).1 ha
  have hq : 0 < height a j := Nat.mul_pos (sizes j).1 ha
  rcases hy.2 t i hi j hj hn with H | H <;> omega

theorem read_initial (hi : Set.InjOn y ↑(Insert.insert root (univ.image due) : Finset (Id h))) :
    (read y (Insert.insert root (univ.image due))).Perm (initial h) := by
  let A : Finset (Id h) := univ.image due
  let f := label y (Insert.insert root A)
  have he : y root ∉ A.image y := by
    intro hx
    obtain ⟨j,hj,hjy⟩ := mem_image.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    have eq := hi (mem_insert_of_mem (show due i ∈ A from mem_image_of_mem _ (mem_univ i)))
      (mem_insert_self _ _) hjy
    cases eq
  have hlabel : f (y root) = .head := label_at hi (mem_insert_self _ _)
  have hall : (A.image y).toList.map f = List.replicate h Job.waiting := by
    have hcard : (A.image y).card = h := by
      have inj : Set.InjOn y ↑A := by
        apply hi.mono
        intro j hj
        exact mem_insert_of_mem (show j ∈ A from hj)
      rw [card_image_of_injOn inj]
      have hd : Function.Injective (due (h := h)) := fun i j he => Sum.inl.inj (Sum.inr.inj he)
      unfold A
      rw [card_image_of_injective _ hd, card_univ, Fintype.card_fin]
    calc
      _ = (A.image y).toList.map (fun _ => Job.waiting) := by
        refine List.map_congr_left ?_
        intro p hp
        obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_toList.mp hp)
        obtain ⟨i,_,rfl⟩ := mem_image.mp hj
        exact label_at hi (mem_insert_of_mem (show due i ∈ A from mem_image_of_mem _ (mem_univ i)))
      _ = _ := by rw [List.map_const',length_toList,hcard]
  change ((Finset.image y (Insert.insert root A)).sort (· ≤ ·) |>.map f).Perm _
  rw [image_insert]
  refine ((sort_perm_toList _ _).trans (toList_insert he)).map f |>.trans ?_
  rw [List.map_cons,hall,hlabel]
  exact List.Perm.refl _

end DSA.Hardness.Head.Timed
