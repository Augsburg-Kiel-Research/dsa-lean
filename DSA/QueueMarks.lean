/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueCoverTape

@[expose] public section

/-!
# Marking a single height class

At a given depth the remaining requests have one common height.
We therefore work with counts. The units are cut at starts. Every
unmarked start has more than r records surviving from an earlier mark.
The same is true for every point needed for the depth argument, since
we include all starts of the original input on every pass.
-/

namespace DSA.Queue.Layer
open Machine.Boxing Finset

abbrev start (i : Item) := i.1.1
abbrev stop (i : Item) := i.1.2.1
abbrev size (i : Item) := i.1.2.2

def On (i : Item) (t : ℚ) : Prop := start i ≤ t ∧ t < stop i
def Touch (i j : Item) : Prop := start i < stop j ∧ start j < stop i

instance (i : Item) (t : ℚ) : Decidable (On i t) := by unfold On; infer_instance
instance (i j : Item) : Decidable (Touch i j) := by unfold Touch; infer_instance

def Sound (xs : Chain) := ∀ i ∈ xs, start i < stop i
def live (xs : Chain) (t : ℚ) := xs.toFinset.filter fun i => On i t
def Cap (xs : Chain) (N : ℕ) := ∀ t, (live xs t).card ≤ N
def common (xs : Chain) (s t : ℚ) := xs.filter fun i => decide (On i s ∧ On i t)

variable {i j : Item} {xs ys : Chain} {m ts : List ℚ} {s t : ℚ} {r : ℕ}

theorem Touch.symm (h : Touch i j) : Touch j i := ⟨h.2,h.1⟩

theorem Touch.on (h : Touch i j) (hi : start i < stop i) (hj : start j < stop j) :
    ∃ t, On i t ∧ On j t :=
  ⟨max (start i) (start j),⟨le_max_left .., max_lt hi h.2⟩,
    le_max_right ..,max_lt h.1 hj⟩

theorem On.touch (h : On i t) (g : On j t) : Touch i j := ⟨h.1.trans_lt g.2,g.1.trans_lt h.2⟩

theorem Includes.on (h : Queue.Includes i j) (g : On j t) : On i t :=
  ⟨h.1.trans g.1,g.2.trans_le h.2⟩

theorem Sound.sub (h : Sound xs) (hs : ys ⊆ xs) : Sound ys := fun _ hi => h _ (hs hi)

theorem Cap.sub {N : ℕ} (h : Cap xs N) (hs : ys ⊆ xs) : Cap ys N := by
  intro t
  apply le_trans _ (h t)
  exact card_le_card (filter_subset_filter _ (fun _ hi => List.mem_toFinset.mpr (hs (List.mem_toFinset.mp hi))))

@[simp] theorem mem_live : i ∈ live xs t ↔ i ∈ xs ∧ On i t := by simp [live]
@[simp] theorem mem_common : i ∈ common xs s t ↔ i ∈ xs ∧ On i s ∧ On i t := by simp [common]

def appendMark (xs : Chain) (r : ℕ) (m : List ℚ) (t : ℚ) :=
  if m.any (fun s => decide (r < (common xs s t).length)) then m else t::m

def marks (xs : Chain) (r : ℕ) (ts : List ℚ) :=
  (ordered ts).foldl (appendMark xs r) []

structure Marked (xs : Chain) (r : ℕ) (ts m : List ℚ) : Prop where
  unique : m.Nodup
  subset : m ⊆ ts
  sparse : ∀ s ∈ m, ∀ t ∈ m, s ≠ t → (common xs s t).length ≤ r
  persists : ∀ t ∈ ts, t ∉ m → ∃ s ∈ m, r < (common xs s t).length

theorem common_symm (xs : Chain) (s t : ℚ) : common xs s t = common xs t s := by
  apply List.filter_congr
  intro i _
  simp [and_comm]

theorem Marked.step (h : Marked xs r ts m) (t : ℚ) (ht : t ∉ ts) :
    Marked xs r (ts ++ [t]) (appendMark xs r m t) := by
  have ht' : t ∉ m := fun e => ht (h.subset e)
  unfold appendMark
  split
  · rename_i hyes
    refine ⟨h.unique,h.subset.trans (List.sublist_append_left ..).subset,h.sparse,?_⟩
    intro u hu hn
    rcases List.mem_append.mp hu with hm | hm
    · exact h.persists u hm hn
    rw [List.mem_singleton.mp hm]
    simpa using hyes
  · rename_i hno
    have low (s : ℚ) (hs : s ∈ m) : (common xs s t).length ≤ r :=
      le_of_not_gt fun hg => hno (List.any_eq_true.mpr ⟨s,hs,decide_eq_true hg⟩)
    refine ⟨List.nodup_cons.mpr ⟨ht',h.unique⟩,?_,?_,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · simp
      · exact List.mem_append_left _ (h.subset hu)
    · intro s hs u hu hn
      rcases List.mem_cons.mp hs with rfl | ha <;> rcases List.mem_cons.mp hu with rfl | hb
      · exact False.elim (hn rfl)
      · rw [common_symm]
        exact low u hb
      · exact low s ha
      · exact h.sparse _ ha _ hb hn
    · intro u hu hn
      have ne : u ≠ t := fun e => hn (List.mem_cons.mpr (.inl e))
      obtain ⟨s,hs,hb⟩ := h.persists u
        ((List.mem_append.mp hu).resolve_right (by simpa using ne))
        (fun e => hn (List.mem_cons_of_mem _ e))
      exact ⟨s,List.mem_cons_of_mem _ hs,hb⟩

theorem marked (xs : Chain) (r : ℕ) (ts : List ℚ) : Marked xs r ts (marks xs r ts) := by
  have fold (ys : List ℚ) (hy : ys.Nodup) :
      Marked xs r ys (ys.foldl (appendMark xs r) []) := by
    induction ys using List.reverseRecOn with
    | nil => exact ⟨by simp,by simp,by simp,by simp⟩
    | append_singleton ys t ih =>
      rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
      have h := List.nodup_append.mp hy
      exact (ih h.1).step _ (fun ht => h.2.2 t ht t (by simp) rfl)
  have he (t : ℚ) : t ∈ ordered ts ↔ t ∈ ts := by simp [ordered]
  have h := fold (ordered ts) (List.Nodup.mergeSort (List.nodup_dedup _))
  exact ⟨h.unique,fun i hi => (he i).mp (h.subset hi),h.sparse,
    fun t ht => h.persists t ((he t).mpr ht)⟩

def hits (m : List ℚ) (i : Item) := m.filter fun t => decide (On i t)

def long (m : List ℚ) (xs : Chain) := xs.filter fun i => decide (3 ≤ (hits m i).length)

@[simp] theorem mem_long : i ∈ long m xs ↔ i ∈ xs ∧ 3 ≤ (hits m i).length := by simp [long]

theorem two_marks (h : Marked xs r ts m) (B : Finset Item)
    (hs : B ⊆ xs.toFinset) (ha : s ∈ m) (hb : t ∈ m) (hn : s ≠ t)
    (both : ∀ i ∈ B, On i s ∧ On i t) : B.card ≤ r := by
  have sub : B ⊆ (common xs s t).toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr (mem_common.mpr ⟨List.mem_toFinset.mp (hs hi),both i hi⟩)
  exact (card_le_card sub).trans ((List.toFinset_card_le _).trans (h.sparse s ha t hb hn))

theorem long_cap (h : Marked xs r ts m) : Cap (long m xs) (2*r) := by
  intro t
  let B := live (long m xs) t
  let L := B.filter fun i => 1 < ((hits m i).toFinset.filter fun s => s ≤ t).card
  let R := B.filter fun i => 1 < ((hits m i).toFinset.filter fun s => ¬s ≤ t).card
  have sub : B ⊆ xs.toFinset := fun i hi => List.mem_toFinset.mpr
    (mem_long.mp (mem_live.mp hi).1).1
  have cover : B ⊆ L ∪ R := by
    intro i hi
    have hc := card_filter_add_card_filter_not (s := (hits m i).toFinset) (fun s => s ≤ t)
    have hl := (mem_long.mp (mem_live.mp hi).1).2
    rw [List.toFinset_card_of_nodup (show (hits m i).Nodup from h.unique.filter _)] at hc
    simp only [L,R,mem_union,mem_filter,hi,true_and]
    omega
  have low : L.card ≤ r := by
    by_cases ne : L.Nonempty
    · obtain ⟨i,hi,last⟩ := exists_max_image L start ne
      obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (mem_filter.mp hi).2
      have all (s : ℚ) (hs : s ∈ (hits m i).toFinset.filter fun s => s ≤ t) :
          s ∈ m ∧ ∀ j ∈ L, On j s := by
        obtain ⟨hh,hst⟩ := mem_filter.mp hs
        obtain ⟨hm,hact⟩ := List.mem_filter.mp (List.mem_toFinset.mp hh)
        refine ⟨hm,fun j hj => ⟨(last j hj).trans (of_decide_eq_true hact).1,
          hst.trans_lt (mem_live.mp (mem_filter.mp hj).1).2.2⟩⟩
      exact two_marks h L ((filter_subset _ _).trans sub) (all u hu).1 (all v hv).1 huv
        fun j hj => ⟨(all u hu).2 j hj,(all v hv).2 j hj⟩
    · simp [not_nonempty_iff_eq_empty.mp ne]
  have high : R.card ≤ r := by
    by_cases ne : R.Nonempty
    · obtain ⟨i,hi,first⟩ := exists_min_image R stop ne
      obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (mem_filter.mp hi).2
      have all (s : ℚ) (hs : s ∈ (hits m i).toFinset.filter fun s => ¬s ≤ t) :
          s ∈ m ∧ ∀ j ∈ R, On j s := by
        obtain ⟨hh,hst⟩ := mem_filter.mp hs
        obtain ⟨hm,hact⟩ := List.mem_filter.mp (List.mem_toFinset.mp hh)
        refine ⟨hm,fun j hj => ⟨(mem_live.mp (mem_filter.mp hj).1).2.1.trans
          (lt_of_not_ge hst).le,(of_decide_eq_true hact).2.trans_le (first j hj)⟩⟩
      exact two_marks h R ((filter_subset _ _).trans sub) (all u hu).1 (all v hv).1 huv
        fun j hj => ⟨(all u hu).2 j hj,(all v hv).2 j hj⟩
    · simp [not_nonempty_iff_eq_empty.mp ne]
  rw [two_mul]
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add low high))

end DSA.Queue.Layer
