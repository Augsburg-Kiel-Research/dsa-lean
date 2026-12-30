/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupPlace

@[expose] public section

namespace DSA.RAM.Grouping
open DSA.Box DSA.Box.Auxiliary DSA.Box.Ordinary Finset
open DSA.Machine DSA.Machine.Tiny DSA.Machine.Tiny.Forest

variable {ι : Type} {X : Instance ι} {τ a b m : ℚ} {A S : Finset ι}
    {k l : ℕ} {f g : ι → ℕ} {D E : ℚ → Prop}

variable {xs rs : List ι} {i : ι} {u v : ℚ}

def fixed (X : Instance ι) (a b : ℚ) (i : ι) :=
  decide (X.start i ≤ a ∧ b ≤ X.stop i)

def moves (X : Instance ι) (a b : ℚ) (i : ι) :=
  decide (a < X.stop i ∧ X.start i < b) && !fixed X a b i

theorem fixed_iff (hab : a < b) :
    fixed X a b i = true ↔ ∀ t, span a b t → X.Active i t := by
  rw [fixed,decide_eq_true_eq]
  constructor
  · exact fun h _ ht => ⟨h.1.trans ht.1,ht.2.trans_le h.2⟩
  · intro h
    obtain ⟨hs,he⟩ := h a ⟨le_rfl,hab⟩
    exact ⟨hs,le_of_not_gt (fun hlt => lt_irrefl _ (h (X.stop i) ⟨he.le,hlt⟩).2)⟩

theorem moves_iff (hab : a < b) :
    moves X a b i = true ↔ (∃ t, span a b t ∧ X.Active i t) ∧ ¬∀ t, span a b t → X.Active i t := by
  have he : a < X.stop i ∧ X.start i < b ↔ ∃ t, span a b t ∧ X.Active i t := by
    constructor
    · exact fun h => ⟨max a (X.start i),⟨le_max_left ..,max_lt hab h.2⟩,
        le_max_right ..,max_lt h.1 (X.valid i)⟩
    · rintro ⟨t,ht,hi⟩
      exact ⟨ht.1.trans_lt hi.2,hi.1.trans_lt ht.2⟩
  rw [moves,Bool.and_eq_true,decide_eq_true_eq,he,← fixed_iff hab]
  cases fixed X a b i <;> simp

def collect (X : Instance ι) (f : ι → ℕ) (p : ℕ → ℚ) (xs : List ι) :=
  xs.foldl (fun w i => Function.update w (f i) (w (f i)+X.height i)) p

variable [DecidableEq ι]

theorem collect_eq (p : ℕ → ℚ) (hn : xs.Nodup) (j : ℕ) :
    collect X f p xs j = p j + added X.height xs.toFinset f j := by
  induction xs generalizing p with
  | nil => simp [collect,added]
  | cons i xs ih =>
    classical
    obtain ⟨hi,hx⟩ := List.nodup_cons.mp hn
    rw [collect,List.foldl_cons,← collect,ih _ hx,List.toFinset_cons,added,added,sum_insert (by simpa : i ∉ xs.toFinset)]
    by_cases h : f i = j
    · subst j
      rw [Function.update_self,ite_eq_left rfl]
      ring
    · rw [Function.update_of_ne (Ne.symm h),ite_eq_right h,zero_add]

/-- Every persistent label is summarized by its row total. Only the
labels that actually change in the range remain in the list. -/
structure History (ι : Type) where
  moving : List ι
  mass : ℕ → ℚ

structure Represents (X : Instance ι) (D : ℚ → Prop) (A : Finset ι) (f : ι → ℕ)
    (h : History ι) : Prop where
  nodup : h.moving.Nodup
  exact_set : h.moving.toFinset = changing X A D
  exact_mass : ∀ j, h.mass j = added X.height (persistent X D A) f j

variable {h : History ι}

def History.load (h : History ι) (X : Instance ι) (f : ι → ℕ) (k : ℕ) (τ : ℚ) :=
  let w := collect X f h.mass h.moving
  fun j => if j < k then min (τ^18) (w j) else 0

def History.send (h : History ι) (X : Instance ι) (g : ι → ℕ) (rs : List ι) (a b : ℚ) :
    History ι :=
  let xs := h.moving ++ rs
  ⟨xs.filter (moves X a b),collect X g h.mass (xs.filter (fixed X a b))⟩

theorem Represents.load (hh : Represents X D A f h) (hd : ∃ t, D t) :
    h.load X f k τ = reserve X D A τ k f := by
  have he : touching X A D = persistent X D A ∪ changing X A D := by
    ext i
    simp only [mem_touching,mem_union,mem_persistent,mem_changing]
    obtain ⟨t,ht⟩ := hd
    by_cases hi : ∀ s, D s → X.Active i s
    · have : ∃ s, D s ∧ X.Active i s := ⟨t,ht,hi t ht⟩
      tauto
    · tauto
  have hs : Disjoint (persistent X D A) (changing X A D) := by
    exact disjoint_left.mpr fun _ hi hj => (mem_changing.mp hj).2 (mem_persistent.mp hi).2
  funext j
  simp only [History.load,reserve,collect_eq _ hh.nodup,hh.exact_mass,hh.exact_set,
    he,added,sum_union hs]

end DSA.RAM.Grouping
