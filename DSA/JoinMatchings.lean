/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinPivotCells

@[expose] public section

/-!
# Reordering and reversing edges of a matching

The list contains oriented pairs. Equality against all symmetric
integer edge weights means a reordering of the underlying unordered
pairs. It preserves vertex multiplicities and allows us to locate
any specified pair.
-/

namespace DSA.Join.Matchings
open scoped Classical

abbrev Pairs (α : Type) := List (α × α)

variable {α : Type} {P Q R : Pairs α} {a b : α}

def vertices (P : Pairs α) := P.flatMap (fun x => [x.1,x.2])

@[simp] theorem vertices_nil : vertices ([] : Pairs α) = [] := rfl
@[simp] theorem vertices_cons (a b : α) (P : Pairs α) :
    vertices ((a,b)::P) = a::b::vertices P := rfl
@[simp] theorem vertices_append (P Q : Pairs α) :
    vertices (P++Q) = vertices P ++ vertices Q := by simp [vertices]

def weight (f : α → α → ℕ) (P : Pairs α) := (P.map fun x => f x.1 x.2).sum

@[simp] theorem weight_nil (f : α → α → ℕ) : weight f [] = 0 := rfl
@[simp] theorem weight_cons (f : α → α → ℕ) (a b : α) (P : Pairs α) :
    weight f ((a,b)::P) = f a b + weight f P := by simp [weight]
@[simp] theorem weight_append (f : α → α → ℕ) (P Q : Pairs α) :
    weight f (P++Q) = weight f P + weight f Q := by simp [weight]

def Same (P Q : Pairs α) := ∀ f : α → α → ℕ, (∀ a b, f a b = f b a) → weight f P = weight f Q

theorem Same.refl (P : Pairs α) : Same P P := fun _ _ => rfl
theorem Same.symm (h : Same P Q) : Same Q P := fun f hf => (h f hf).symm
theorem Same.trans (h : Same P Q) (g : Same Q R) : Same P R :=
  fun f hf => (h f hf).trans (g f hf)

theorem Same.prepend (h : Same P Q) (a b : α) : Same ((a,b)::P) ((a,b)::Q) :=
  fun f hf => by simp [h f hf]

theorem occurrences (a : α) (P : Pairs α) :
    (vertices P).count a = weight (fun x y =>
       (if x = a then 1 else 0) + (if y = a then 1 else 0)) P := by
  induction P with
  | nil => simp
  | cons p P ih =>
    obtain ⟨x,y⟩ := p
    simp [List.count_cons,ih]
    omega

theorem Same.perm (h : Same P Q) : (vertices P).Perm (vertices Q) := by
  apply List.perm_iff_count.mpr
  intro i
  rw [occurrences,occurrences]
  exact h _ (fun x y => add_comm _ _)

noncomputable def test (a b x y : α) : ℕ := if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then 1 else 0

theorem has_edge : 0 < weight (test a b) P ↔ (a,b) ∈ P ∨ (b,a) ∈ P := by
  induction P with
  | nil => simp
  | cons p P ih =>
    obtain ⟨x,y⟩ := p
    simp only [weight_cons,Nat.add_pos_iff_pos_or_pos,ih,List.mem_cons,Prod.mk.injEq]
    unfold test
    split <;> simp_all <;> grind

theorem Same.locate (h : Same ((a,b)::P) Q) :
    ∃ U V, Q = U ++ (a,b)::V ∨ Q = U ++ (b,a)::V := by
  have he : weight (test a b) ((a,b)::P) = weight (test a b) Q :=
    h _ (by intros; unfold test; split <;> split <;> grind)
  have hh : 0 < weight (test a b) Q := by rw [← he]; simp [test]
  rcases has_edge.mp hh with hm|hm
  · obtain ⟨U,V,hq⟩ := List.append_of_mem hm
    exact ⟨U,V,Or.inl hq⟩
  · obtain ⟨U,V,hq⟩ := List.append_of_mem hm
    exact ⟨U,V,Or.inr hq⟩

theorem expose (ha : a ∈ vertices P) : ∃ b R, Same P ((a,b)::R) := by
  induction P with
  | nil => simp at ha
  | cons p P ih =>
    obtain ⟨x,y⟩ := p
    simp only [vertices_cons,List.mem_cons] at ha
    rcases ha with rfl|rfl|ha
    · exact ⟨_,_,Same.refl _⟩
    · exact ⟨x,P,fun f hf => by simp [hf x]⟩
    · obtain ⟨b,R,h⟩ := ih ha
      exact ⟨b,(x,y)::R,fun f hf => by simp [h f hf,add_left_comm]⟩

end DSA.Join.Matchings
