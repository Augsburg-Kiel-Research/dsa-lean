/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepCompression

@[expose] public section

/-!
# Weighted ranks by endpoint and input identifier

The same scan computes the rank in the two endpoint orders and in the
input order used for stacking an ordinary group. Ties in endpoint order
are resolved by the original identifier.
-/
namespace DSA.Machine.Tiny

open DSA.Box Finset
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {ι : Type} {X : Instance ι} {tag : ι ↪ ℕ} {key : ι → ℚ}

def before (tag : ι ↪ ℕ) (key : ι → ℚ) (i j : ι) :=
  decide (key i < key j) || (decide (key i = key j) && decide (tag i < tag j))

def rank (X : Instance ι) (tag : ι ↪ ℕ) (A : Finset ι) (key : ι → ℚ) (i : ι) :=
  ∑ j ∈ A.filter (fun j => before tag key j i), X.height j

theorem before_trans {i j k : ι} (h : before tag key i j) (h' : before tag key j k) :
    before tag key i k := by
  simp only [before,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at *
  rcases h with h | ⟨e,h⟩ <;> rcases h' with h' | ⟨e',h'⟩
  · exact Or.inl (h.trans h')
  · exact Or.inl (h.trans_eq e')
  · exact Or.inl (e.trans_lt h')
  · exact Or.inr ⟨e.trans e',h.trans h'⟩

theorem before_total (tag : ι ↪ ℕ) (key : ι → ℚ) {i j : ι} (hne : i ≠ j) :
    before tag key i j ∨ before tag key j i := by
  simp only [before,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  rcases lt_trichotomy (key i) (key j) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases (tag.injective.ne hne).lt_or_gt with h' | h'
    · exact Or.inl (Or.inr ⟨h,h'⟩)
    · exact Or.inr (Or.inr ⟨h.symm,h'⟩)
  · exact Or.inr (Or.inl h)

theorem rank_spec (X : Instance ι) (tag : ι ↪ ℕ) (A : Finset ι) (key : ι → ℚ) :
    Ranked X A key (rank X tag A key) := by
  classical
  let L := fun i => A.filter (fun j => before tag key j i)
  have he (i : ι) : rank X tag A key i + X.height i = ∑ j ∈ insert i (L i), X.height j := by
    rw [sum_insert (by simp [L,before]),add_comm]
    rfl
  have hb (i j : ι) (hi : i ∈ A) (h : before tag key i j) :
      rank X tag A key i + X.height i ≤ rank X tag A key j := by
    rw [he]
    apply sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => (X.pos k).le)
    intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · exact mem_filter.mpr ⟨hi,h⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp hk).1,before_trans (mem_filter.mp hk).2 h⟩
  refine ⟨fun _ _ => sum_nonneg fun j _ => (X.pos j).le,?_,?_,?_⟩
  · intro i hi
    rw [he]
    exact sum_le_sum_of_subset_of_nonneg (insert_subset hi (filter_subset _ _))
      (fun j _ _ => (X.pos j).le)
  · intro i hi j hj hn
    exact (before_total tag key hn).imp (hb _ _ hi) (hb _ _ hj)
  · exact fun i hi j _ h => hb i j hi (by simp [before,h])

def endpoints (X : Instance ι) (tag : ι ↪ ℕ) (A : Finset ι) : Ranks X A :=
  ⟨_,_,rank_spec X tag A X.start,rank_spec X tag A (fun i => -X.stop i)⟩

def earlier (key : Boxing.Item → ℚ) (u v : Boxing.Item) :=
  decide (key u < key v) || (decide (key u = key v) && decide (u.2 < v.2))

def weight (key : Boxing.Item → ℚ) (xs : List Boxing.Item) (i : Boxing.Item) :=
  ((xs.filter fun j => earlier key j i).map (fun r => r.1.2.2)).sum

def left (i : Boxing.Item) := i.1.1
def right (i : Boxing.Item) := -i.1.2.1
def zero (_ : Boxing.Item) : ℚ := 0

theorem weight_eq [DecidableEq ι] (k : Boxing.Item → ℚ) (X : Instance ι) (tag : ι ↪ ℕ)
    {xs : List ι} (hn : xs.Nodup) (i : ι) :
    weight k (xs.map (Boxing.item X tag)) (Boxing.item X tag i) =
      rank X tag xs.toFinset (k ∘ Boxing.item X tag) i := by
  rw [weight,List.filter_map,List.map_map,rank]
  rw [← List.sum_toFinset _ (hn.filter _),List.toFinset_filter]
  rfl

theorem left_time : ComputableInPolyTime left Boxing.itemCode encRat := (fst _ _).fst'
theorem right_time : ComputableInPolyTime right Boxing.itemCode encRat :=
  rat_neg.comp (fst _ _).snd'.fst'
theorem zero_time : ComputableInPolyTime zero Boxing.itemCode encRat := const 0

theorem earlier_time {k : Boxing.Item → ℚ} (hk : ComputableInPolyTime k Boxing.itemCode encRat) :
    ComputableInPolyTime (fun p : Boxing.Item × Boxing.Item => earlier k p.2 p.1)
      (encProd Boxing.itemCode Boxing.itemCode) encBool := by
  have hi := hk.comp (snd Boxing.itemCode Boxing.itemCode)
  have hj := hk.comp (fst Boxing.itemCode Boxing.itemCode)
  exact bool_or.comp ((rat_lt' hi hj).prod (bool_and.comp
    ((rat_eq' hi hj).prod (unary_lt' (snd _ _).snd' (fst _ _).snd'))))

theorem weight_time {k : Boxing.Item → ℚ} (hk : ComputableInPolyTime k Boxing.itemCode encRat) :
    ComputableInPolyTime (fun p : List Boxing.Item × Boxing.Item => weight k p.1 p.2)
      (encProd (encList Boxing.itemCode) Boxing.itemCode) encRat :=
  rat_sum.comp ((ComputableInPolyTime.map (fst rowCode encUnary).snd'.snd').comp
    (filterWith (earlier_time hk) (snd _ _) (fst _ _)))

end DSA.Machine.Tiny
