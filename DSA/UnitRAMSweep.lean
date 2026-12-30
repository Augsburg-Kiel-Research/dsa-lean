/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.UnitRAMPlan

@[expose] public section

/-!
# Recover auxiliary boxes by scanning arrivals

Within a band of rows, maintain the maximum departure of the
current component. A new component begins exactly when the next
arrival is strictly later. Equality creates no gap in a half-open
timeline. The member list of each component accumulates in reverse.
-/
namespace DSA.Box.Fast
open Finset Algorithm
variable {ι : Type} {X : Instance ι} {b s m n d R : ℕ} {u : ℚ} {ms : List ℚ}
    {xs ys zs : List ι}

structure Chain (X : Instance ι) (lo hi : ℚ) (xs : List ι) : Prop where
  nonempty : xs ≠ []
  min : ∀ i ∈ xs, lo ≤ X.start i
  upper : ∀ i ∈ xs, X.stop i ≤ hi
  full : ∀ t, lo ≤ t → t < hi → ∃ i ∈ xs, X.Active i t

variable {lo hi : ℚ} {i : ι}

theorem Chain.one (X : Instance ι) (i : ι) : Chain X (X.start i) (X.stop i) [i] :=
  ⟨by simp,by simp,by simp,fun _ hl hr => ⟨i,by simp,hl,hr⟩⟩

theorem Chain.grow (h : Chain X lo hi xs) (hl : lo ≤ X.start i) (hr : X.start i ≤ hi) :
    Chain X lo (max hi (X.stop i)) (i :: xs) := by
  refine ⟨by simp,?_,?_,?_⟩
  · intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact hl
    · exact h.min _ hj
  · intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact le_max_right _ _
    · exact (h.upper _ hj).trans (le_max_left _ _)
  · intro t h₁ h₂
    rcases lt_or_ge t hi with ht|ht
    · obtain ⟨j,hj,hjt⟩ := h.full t h₁ ht
      exact ⟨j,List.mem_cons_of_mem _ hj,hjt⟩
    · exact ⟨i,List.mem_cons_self,hr.trans ht,(lt_max_iff.mp h₂).resolve_left ht.not_gt⟩

theorem Chain.piece (h : Chain X lo hi xs) : Pieces X xs [xs] := by
  refine ⟨by simp,by simpa using h.nonempty,?_,?_⟩
  · intro t
    exact (List.length_filter_le _ _).trans (by simp)
  · intro t ht
    obtain ⟨ys,hy,hyt⟩ := units_pos.mp ht
    rw [List.mem_singleton.mp hy] at hyt
    obtain ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩ := (hull_iff _ _ _).mp hyt
    exact h.full t ((h.min _ ha).trans ha') (hb'.trans_le (h.upper _ hb))

def sweep (X : Instance ι) : ℚ → List ι → List ι → List (List ι)
  | _, group, [] => [group]
  | hi, group, i :: tail =>
    if hi < X.start i then group :: sweep X (X.stop i) [i] tail
    else sweep X (max hi (X.stop i)) (i :: group) tail

def components (X : Instance ι) : List ι → List (List ι)
  | [] => []
  | i :: tail => sweep X (X.stop i) [i] tail

theorem sweep_spec (hc : Chain X lo hi ys) (ho : Arrivals X xs)
    (hl : ∀ i ∈ xs, lo ≤ X.start i) : Pieces X (ys ++ xs) (sweep X hi ys xs) := by
  induction xs generalizing lo hi ys with
  | nil => simpa [sweep] using hc.piece
  | cons i xs ih =>
    have hh := List.pairwise_cons.mp ho
    have hu := hl i List.mem_cons_self
    rw [sweep]
    split
    · rename_i h
      have hy := ih (Chain.one X i) hh.2 hh.1
      apply hc.piece.join hy (.refl _) (m:=X.start i)
      · exact fun j hj => (hc.upper j hj).trans h.le
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact le_rfl
        · exact hh.1 _ hj
    · rename_i h
      have hy := ih (hc.grow hu (le_of_not_gt h)) hh.2
        (fun j hj => hl j (List.mem_cons_of_mem _ hj))
      have hp : (ys ++ i :: xs).Perm ((i :: ys) ++ xs) := List.perm_middle
      refine ⟨hy.perm.trans hp.symm,hy.nonempty,hy.one,?_⟩
      intro t ht
      obtain ⟨j,hj,hjt⟩ := hy.live t ht
      exact ⟨j,hp.mem_iff.mpr hj,hjt⟩

theorem components_spec (ho : Arrivals X xs) : Pieces X xs (components X xs) := by
  cases xs with
  | nil => constructor <;> simp [components]
  | cons i xs =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp ho
    exact sweep_spec (Chain.one X i) h₂ h₁

end DSA.Box.Fast
