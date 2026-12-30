/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCarry

@[expose] public section

namespace DSA.RAM.Grouping
open DSA.Box DSA.Box.Auxiliary DSA.Box.Ordinary Finset
open DSA.Machine DSA.Machine.Tiny DSA.Machine.Tiny.Forest

variable {ι : Type} {X : Instance ι} {τ a b m : ℚ} {A S : Finset ι}
    {k l : ℕ} {f g : ι → ℕ} {D E : ℚ → Prop}

variable {e : ι → ℚ} {xs : List ι}

def seek (X : Instance ι) (e : ι → ℚ) : ℚ → List ι → ℚ
  | _, [] => 0
  | c, i::is => if c ≤ X.height i then e i else seek X e (c-X.height i) is

def threshold (X : Instance ι) (e : ι → ℚ) (c : ℚ) (xs : List ι) :=
  seek X e c (xs.mergeSort (fun i j => decide (e i ≤ e j)))

theorem seek_eq (hp : xs.Pairwise (fun i j => e i ≤ e j)) (ht : 0 < τ)
    (hu : τ ≤ (xs.map X.height).sum) :
    let m := seek X e τ xs
    (∃ i ∈ xs, m = e i) ∧
    τ ≤ ((xs.filter (fun i => decide (e i ≤ m))).map X.height).sum ∧
    ∀ t < m, ((xs.filter (fun i => decide (e i ≤ t))).map X.height).sum < τ := by
  induction xs generalizing τ with
  | nil => simp at hu; linarith
  | cons i xs ih =>
    obtain ⟨hl,hr⟩ := List.pairwise_cons.mp hp
    dsimp only [seek]
    split
    · rename_i h
      refine ⟨⟨i,by simp,rfl⟩,?_,?_⟩
      · simp only [List.filter_cons,le_refl,decide_true,↓reduceIte,List.map_cons,List.sum_cons]
        exact h.trans (le_add_of_nonneg_right (List.sum_nonneg fun x hx => by
          obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
          exact (X.pos j).le))
      · intro t hti
        have hz : ((i::xs).filter fun j => decide (e j ≤ t)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro j hj
          have hh : e i ≤ e j := (List.mem_cons.mp hj).elim (fun h => h ▸ le_rfl) (hl j)
          exact fun h => (hti.trans_le hh).not_ge (of_decide_eq_true h)
        simpa [hz]
    · rename_i h
      simp only [List.map_cons,List.sum_cons] at hu
      obtain ⟨⟨j,hj,hj'⟩,h₁,h₂⟩ := ih hr (by linarith : 0 < τ-X.height i) (by linarith)
      have hi : e i ≤ seek X e (τ-X.height i) xs := hj'.symm ▸ hl _ hj
      refine ⟨⟨j,List.mem_cons_of_mem _ hj,hj'⟩,?_,?_⟩
      · simp only [List.filter_cons,hi,decide_true,↓reduceIte,List.map_cons,List.sum_cons]
        linarith
      · intro t ht'
        specialize h₂ t ht'
        by_cases hit : e i ≤ t
        · simp only [List.filter_cons,hit,decide_true,↓reduceIte,List.map_cons,List.sum_cons]
          linarith
        · simp only [List.filter_cons,hit,decide_false,Bool.false_eq_true,↓reduceIte]
          linarith [X.pos i]

variable [DecidableEq ι]

theorem threshold_spec (e : ι → ℚ) (hn : xs.Nodup) (ht : 0 < τ)
    (hm : τ ≤ ∑ i ∈ xs.toFinset, X.height i) :
    let m := threshold X e τ xs
    (∃ i ∈ xs.toFinset, m = e i) ∧ Crosses X xs.toFinset e τ m := by
  let ys := xs.mergeSort fun i j => decide (e i ≤ e j)
  have he : ys.Perm xs := List.mergeSort_perm _ _
  have hp : ys.Pairwise (fun i j => e i ≤ e j) := by
    apply List.Pairwise.imp _ (List.pairwise_mergeSort
      (le := fun i j => decide (e i ≤ e j)) _ _ xs)
    · exact fun h => of_decide_eq_true h
    · exact fun _ _ _ hij hjk => decide_eq_true (le_trans (of_decide_eq_true hij)
        (of_decide_eq_true hjk))
    · intro i j
      simp [le_total]
  have hs : ys.toFinset = xs.toFinset := by ext; simp [he.mem_iff]
  have hy := he.nodup_iff.mpr hn
  rw [← hs, List.sum_toFinset _ hy] at hm
  obtain ⟨⟨i,hi,hi'⟩,hlo,hup⟩ := seek_eq hp ht hm
  have hh (t : ℚ) : massAt X xs.toFinset e t =
      ((ys.filter (fun i => decide (e i ≤ t))).map X.height).sum := by
    rw [massAt,through,← hs,← List.sum_toFinset _ (hy.filter _)]
    simp [List.toFinset_filter]
  exact ⟨⟨i,List.mem_toFinset.mpr (he.mem_iff.mp hi),hi'⟩,by rw [hh];exact hlo,
    fun t h => (hh t).trans_lt (hup t h)⟩

end DSA.RAM.Grouping
