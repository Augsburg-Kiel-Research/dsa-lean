/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMMarkProgram

@[expose] public section

/-!
# State for interval coloring on the RAM

A blocked inherited row carries the largest endpoint sentinel. A
newly allocated row stores the stop of its last occupant. At every
subsequent arrival the occupied rows coincide with the forbidden set
in the greedy coloring specification, including ties at a departure.
-/
namespace DSA.RAM.Rows
open Block Finset
open Box (here)
open Box.Algorithm
open Strips (width narrow two)
open Recover (Store Cmd Reg Base get got get_spec)
open scoped DSA.RAM.Block
variable {n a e j W u k i : ℕ} {l r c m : ℕ → ℕ} {X : Instance ℕ}
    {xs ys zs : List ℕ} {I : Input} {s t : Store} {F G : Finset ℕ}

def busy (X : Instance ℕ) (F G : Finset ℕ) (c : ℕ → ℕ) (j : ℕ) :=
  F ∪ (here X G (X.start j)).image c

def later (X : Instance ℕ) (G : Finset ℕ) (j : ℕ) :=
  ∀ i ∈ G, X.start i ≤ X.start j

structure Holds (X : Instance ℕ) (l : ℕ → ℕ) (W : ℕ) (F G : Finset ℕ)
    (c : ℕ → ℕ) (m : ℕ → ℤ) : Prop where
  bounded : ∀ a, ∃ t : ℕ, m a = (t:ℤ) ∧ t ≤ W
  exact_at : ∀ j, l j < W → later X G j → ∀ a,
    (l j:ℤ) < m a ↔ a ∈ busy X F G c j

variable {mem : ℕ → ℤ}

theorem init_holds (h : ∀ a, mem a = if a ∈ F then (W:ℤ) else 0) : Holds X l W F ∅ c mem := by
  constructor
  · intro a
    rw [h]
    split
    · exact ⟨W,rfl,le_refl _⟩
    · exact ⟨0,rfl,Nat.zero_le _⟩
  · intro j hj _ a
    by_cases ha : a ∈ F
    · simp [h,ha,hj,busy]
    · simp [h,ha,busy,here]

theorem busy_shrink (h : later X G i) (hij : X.start i ≤ X.start j) :
    busy X F G c j ⊆ busy X F G c i := by
  intro a ha
  rcases mem_union.mp ha with ha|ha
  · exact mem_union_left _ ha
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
  obtain ⟨hu,ht⟩ := mem_filter.mp hz
  exact mem_union_right _ (mem_image.mpr
    ⟨z,mem_filter.mpr ⟨hu,h z hu,hij.trans_lt ht.2⟩,rfl⟩)

def add (c : ℕ → ℕ) (i a j : ℕ) := if j = i then a else c j

theorem busy_add (hi : i ∉ G) (a : ℕ) :
    busy X F (insert i G) (add c i a) j =
      (if X.Active i (X.start j) then insert a (busy X F G c j) else busy X F G c j) := by
  have he : (here X G (X.start j)).image (add c i a) = (here X G (X.start j)).image c := by
    apply image_congr
    intro z hz
    have hn : z ≠ i := fun e => hi (e ▸ (mem_filter.mp hz).1)
    exact ite_eq_right hn
  by_cases ha : X.Active i (X.start j)
  · have hh : here X (insert i G) (X.start j) = insert i (here X G (X.start j)) := by
      simp [here,filter_insert,ha]
    rw [ite_eq_left ha,busy,hh,image_insert,he,union_insert]
    simp [add,busy]
  · have hh : here X (insert i G) (X.start j) = here X G (X.start j) := by
      simp [here,filter_insert,ha]
    rw [ite_eq_right ha,busy,hh,he]
    rfl

theorem Holds.step (h : Holds X l W F G c mem) (hx : Recover.Ranked X l r)
    (hi : i ∉ G) (hu : later X G i) (hr : r i ≤ W) (ha : a ∉ busy X F G c i) :
    Holds X l W F (insert i G) (add c i a) (Function.update mem a (r i)) := by
  constructor
  · intro z
    by_cases hz : z = a
    · exact ⟨r i,by simp [hz],hr⟩
    · rw [Function.update_of_ne hz]
      exact h.bounded z
  · intro j hj hnew z
    have hij := hnew i (mem_insert_self _ _)
    have h' : later X G j := fun y hy => hnew y (mem_insert_of_mem hy)
    have hh : a ∉ busy X F G c j := fun hh => ha (busy_shrink hu hij hh)
    have he : X.Active i (X.start j) ↔ (l j:ℤ) < (r i:ℤ) := by
      rw [Instance.Active,and_iff_right hij,hx.start,hx.stop]
      simp
    rw [busy_add hi]
    by_cases hz : z = a
    · subst z
      split <;> simp [hh,← he] <;> assumption
    · rw [Function.update_of_ne hz,h.exact_at _ hj h']
      split <;> simp [hz]

theorem below_fresh (h : k < fresh F) : k ∈ F := by
  by_contra hn
  have hb : k ∈ range (F.card+1) \ F := mem_sdiff.mpr
    ⟨mem_range.mpr (h.trans_le ((fresh_le _).trans (Nat.le_succ _))),hn⟩
  exact h.not_ge (min'_le _ _ hb)

theorem fresh_bound : fresh (busy X F G c i) ≤ F.card + G.card := by
  apply (fresh_le _).trans
  exact (card_union_le _ _).trans (Nat.add_le_add_left
    (card_image_le.trans (card_filter_le _ _)) _)

end DSA.RAM.Rows
