/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueMarks

@[expose] public section

/-!
# Two counters for a stage

The first counter counts marks strictly before the start. In particular,
a request starting at a mark stays in the cohort ending at that mark.
The second counter groups the endpoints of long requests. Endpoints
at a start contribute to the initial value and endpoints at a departure
are excluded from the final value.
-/

namespace DSA.Queue.Layer
open Machine.Boxing Finset

def prior (m : List ℚ) (t : ℚ) := (m.filter fun u => decide (u < t)).length
def passed (m : List ℚ) (t : ℚ) := (m.filter fun u => decide (u ≤ t)).length
def events (ys : Chain) := ys.map start ++ ys.map stop
def init (m ev : List ℚ) (b : ℕ) (i : Item) := (prior m (start i),passed ev (start i) / b)
def fin (m ev : List ℚ) (b : ℕ) (i : Item) := (prior m (stop i),prior ev (stop i) / b)

def same (m ev : List ℚ) (b : ℕ) (i : Item) := decide (init m ev b i = fin m ev b i)

abbrev remain (m ev : List ℚ) (b : ℕ) (xs : Chain) := xs.filter (same m ev b)
def retained (m ev : List ℚ) (b : ℕ) (xs : Chain) :=
  xs.filter fun i => !same m ev b i && decide ((hits m i).length < 3)

variable {m ev ts : List ℚ} {s t : ℚ} {xs ys : Chain} {i j : Item} {b : ℕ}

@[simp] theorem mem_remain :
    i ∈ remain m ev b xs ↔ i ∈ xs ∧ init m ev b i = fin m ev b i := by
  simp [remain,same]

@[simp] theorem mem_retained :
    i ∈ retained m ev b xs ↔ i ∈ xs ∧ init m ev b i ≠ fin m ev b i ∧ (hits m i).length < 3 := by
  simp [retained,same]

theorem count_mono {α : Type} (l : List α) {f g : α → Bool}
    (h : ∀ i ∈ l, f i → g i) : (l.filter f).length ≤ (l.filter g).length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hh := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have hg := h i (List.mem_cons_self ..)
    simp only [List.filter_cons]
    split <;> split <;> simp_all ; omega

theorem prior_mono (m : List ℚ) (h : s ≤ t) : prior m s ≤ prior m t :=
  count_mono m fun _ _ g => decide_eq_true (lt_of_lt_of_le (of_decide_eq_true g) h)

theorem passed_mono (m : List ℚ) (h : s ≤ t) : passed m s ≤ passed m t :=
  count_mono m fun _ _ g => decide_eq_true (le_trans (of_decide_eq_true g) h)

theorem prior_passed (m : List ℚ) (h : s ≤ t) : prior m s ≤ passed m t :=
  count_mono m fun _ _ g => decide_eq_true (le_of_lt (lt_of_lt_of_le (of_decide_eq_true g) h))

theorem passed_prior (m : List ℚ) (h : s < t) : passed m s ≤ prior m t :=
  count_mono m fun _ _ g => decide_eq_true (lt_of_le_of_lt (of_decide_eq_true g) h)

theorem prior_hits (m : List ℚ) (hi : start i < stop i) :
    prior m (start i) + (hits m i).length = prior m (stop i) := by
  induction m with
  | nil => rfl
  | cons t m ih =>
    change prior m (start i) + (hits m i).length = prior m (stop i) at ih
    simp only [prior,hits,List.filter_cons] at ih ⊢
    by_cases h : t < start i
    · have hnot : ¬ On i t := fun ht => h.not_ge ht.1
      simp only [decide_eq_true_iff,ite_eq_left h,ite_eq_left (h.trans hi),ite_eq_right hnot,List.length_cons]; omega
    · by_cases ht : t < stop i
      · have hy : On i t := ⟨le_of_not_gt h,ht⟩
        simp only [decide_eq_true_iff,ite_eq_right h,ite_eq_left ht,ite_eq_left hy,List.length_cons]; omega
      · have hy : ¬ On i t := fun hh => ht hh.2
        simp only [decide_eq_true_iff,ite_eq_right h,ite_eq_right ht,ite_eq_right hy]; exact ih

theorem no_hit (he : init m ev b i = fin m ev b i) (hi : start i < stop i) :
    hits m i = [] := by
  have hh := prior_hits m hi
  have hk : prior m (start i) = prior m (stop i) := congrArg Prod.fst he
  exact List.length_eq_zero_iff.mp (by omega)

theorem no_active_mark (he : init m ev b i = fin m ev b i) (ht : t ∈ m) (ha : On i t) :
    False := by
  have hm : t ∈ hits m i := List.mem_filter.mpr ⟨ht,decide_eq_true ha⟩
  rw [no_hit he (ha.1.trans_lt ha.2)] at hm
  contradiction

theorem no_skip (m : List ℚ) (h : prior m s = prior m t)
    {u : ℚ} (hm : u ∈ m) (hs : s ≤ u) (ht : u < t) : False := by
  let e : Item := ((s,t,1),0)
  have he : u ∈ hits m e := List.mem_filter.mpr ⟨hm,decide_eq_true ⟨hs,ht⟩⟩
  have hp := List.length_pos_of_mem he
  have hl := prior_hits m (i := e) (hs.trans_lt ht)
  change prior m s + _ = prior m t at hl
  omega

theorem init_le_fin (m ev : List ℚ) (b : ℕ) (hi : start i < stop i) :
    init m ev b i ≤ fin m ev b i :=
  ⟨prior_mono m hi.le,Nat.div_le_div_right (passed_prior ev hi)⟩

theorem fin_le_init (m ev : List ℚ) (b : ℕ) (h : stop i ≤ start j) :
    fin m ev b i ≤ init m ev b j :=
  ⟨prior_mono m h,Nat.div_le_div_right (prior_passed ev h)⟩

theorem cohort_common (hi : i ∈ retained m ev b xs) (hs : Sound xs)
    (he : init m ev b i = init m ev b j) : start j < stop i := by
  obtain ⟨hi,hn,_⟩ := mem_retained.mp hi
  exact lt_of_not_ge fun hl => hn (le_antisymm (init_le_fin _ _ _ (hs _ hi))
    ((fin_le_init _ _ _ hl).trans_eq he.symm))

theorem same_touch (hi : init m ev b i = fin m ev b i)
    (hj : init m ev b j = fin m ev b j) (ht : Touch i j) :
    init m ev b i = init m ev b j := by
  apply le_antisymm
  · rw [hj]
    exact ⟨prior_mono _ ht.1.le,Nat.div_le_div_right (passed_prior _ ht.1)⟩
  · rw [hi]
    exact ⟨prior_mono _ ht.2.le,Nat.div_le_div_right (passed_prior _ ht.2)⟩

theorem gone (hs : Sound xs) (hi : i ∈ long m xs) : init m ev b i ≠ fin m ev b i := by
  obtain ⟨h,hc⟩ := mem_long.mp hi
  intro he
  rw [no_hit he (hs _ h)] at hc
  contradiction

theorem disjoint (hs : Sound xs) (hi : i ∈ remain m ev b xs) : i ∉ long m xs :=
  fun h => gone hs h (mem_remain.mp hi).2

theorem cap_next {r N : ℕ} (hm : Marked xs r ts m) (hx : xs.Nodup)
    (hs : ∀ i ∈ xs, start i ∈ ts) (hl : Cap xs N) :
    Cap (remain m ev b xs) (N-(r+1)) := by
  let ys := remain m ev b xs
  intro t
  by_cases hn : (live ys t).Nonempty
  · obtain ⟨i,hi,last⟩ := exists_max_image _ start hn
    obtain ⟨hy,ha⟩ := mem_live.mp hi
    obtain ⟨hj,he⟩ := mem_remain.mp hy
    have hu : start i ∉ m := fun e => no_active_mark he e ⟨le_rfl,ha.1.trans_lt ha.2⟩
    obtain ⟨s,hsm,hshare⟩ := hm.persists _ (hs i hj) hu
    let B := common xs s (start i)
    have hsub : live ys t ∪ B.toFinset ⊆ live xs (start i) := by
      intro j hj
      rcases mem_union.mp hj with h | h
      · obtain ⟨hy,hact⟩ := mem_live.mp h
        exact mem_live.mpr ⟨(mem_remain.mp hy).1,last _ h,ha.1.trans_lt hact.2⟩
      · obtain ⟨hx,_,ha⟩ := mem_common.mp (List.mem_toFinset.mp h)
        exact mem_live.mpr ⟨hx,ha⟩
    have hd : Disjoint (live ys t) B.toFinset := by
      refine Finset.disjoint_left.mpr ?_
      intro j hj hb
      exact no_active_mark (mem_remain.mp (mem_live.mp hj).1).2 hsm
        (mem_common.mp (List.mem_toFinset.mp hb)).2.1
    have he := (card_le_card hsub).trans (hl _)
    rw [card_union_of_disjoint hd,List.toFinset_card_of_nodup (show B.Nodup from hx.filter _)] at he
    change r < B.length at hshare
    change (live ys t).card ≤ _
    omega
  · simp [show live (remain m ev b xs) t = ∅ from not_nonempty_iff_eq_empty.mp hn]

end DSA.Queue.Layer
