/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PivotGreedy

@[expose] public section

namespace DSA.Project.Pivot

open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι} {p : Params}

variable {A : Finset ι} {b : ℚ}

def implements (step : List ℚ → ℚ → List ℚ) (X : Instance ι) (A : Finset ι) (b : ℚ) :=
  ∀ m x, step m x = if small X (gap X A m.toFinset x) b then m else x::m

structure Result (X : Instance ι) (A : Finset ι) (b : ℚ) (l m : List ℚ) : Prop where
  sub : m ⊆ l
  ok : adequate X (seen X A l) m.toFinset b
  cost : ∀ T, adequate X A T b → m.length ≤ (charged T m.toFinset).card

theorem solve {step : List ℚ → ℚ → List ℚ} (h : implements step X A b) (hb : 0 ≤ b)
    {l : List ℚ} (hs : l.Pairwise (· ≤ ·)) : Result X A b l (l.reverse.foldl step []) := by
  induction l with
  | nil =>
    refine ⟨List.Subset.refl _,fun t => ?_,fun _ _ => Nat.zero_le _⟩
    simpa [missed,seen] using hb
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.pairwise_cons.mp hs
    have hi := ih hl
    let m := l.reverse.foldl step []
    rw [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,h]
    split
    · rename_i hn
      have hm (u : ℚ) (hu : u ∈ m.toFinset) := hx u (hi.sub (List.mem_toFinset.mp hu))
      exact ⟨hi.sub.trans (List.subset_cons_of_subset _ (List.Subset.refl _)),
        extend_skip hi.ok hx hm hn,hi.cost⟩
    · rename_i hn
      refine ⟨List.cons_subset_cons _ hi.sub,?_,?_⟩
      · rw [List.toFinset_cons]
        exact extend_mark hi.ok
      · intro T ht
        rw [List.toFinset_cons,List.length_cons]
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (hi.cost T ht) (charge ht hn))

theorem minimum {step : List ℚ → ℚ → List ℚ} (h : implements step X A b) (hb : 0 ≤ b)
    {l : List ℚ} (hs : l.Pairwise (· ≤ ·)) (ha : ∀ i ∈ A, X.start i ∈ l) (q : ℕ) :
    (l.reverse.foldl step []).length ≤ q ↔ ∃ T : Finset ℚ, T.card ≤ q ∧ adequate X A T b := by
  have hr := solve h hb hs
  have he : seen X A l = A := filter_true_of_mem ha
  constructor
  · intro hn
    exact ⟨_,(List.toFinset_card_le _).trans hn,he ▸ hr.ok⟩
  · rintro ⟨T,ht,hok⟩
    exact (hr.cost T hok).trans ((card_le_card (filter_subset _ _)).trans ht)

end
end DSA.Project.Pivot
