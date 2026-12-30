/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueClocks

@[expose] public section

/-!
# Local variation of long requests

Two starts in one unit differ in their endpoint counts by at most 4r.
The second counter also bounds the number of long requests partly
intersecting a child. These bounds are independent of the number of
requests in the whole instance.
-/

namespace DSA.Queue.Layer
open Machine.Boxing Finset

variable {m ts : List ℚ} {s t : ℚ} {xs ys : Chain} {i j : Item} {b r : ℕ}

theorem count_cover (xs : Chain) (p q f : Item → Bool)
    (h : ∀ i ∈ xs, p i → q i = true ∨ f i = true) :
    (xs.filter p).length ≤ (xs.filter q).length + (xs.filter f).length := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have hh := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have hg := h i (List.mem_cons_self ..)
    cases a : p i <;> cases b : q i <;> cases c : f i <;>
      simp [a,b,c] at hg ⊢ <;> omega

theorem count_joint (xs : Chain) (p q f : Item → Bool)
    (hp : ∀ i ∈ xs, p i → f i = true)
    (hq : ∀ i ∈ xs, q i → f i = true)
    (hn : ∀ i ∈ xs, p i → q i ≠ true) :
    (xs.filter p).length + (xs.filter q).length ≤ (xs.filter f).length := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have hh := ih (fun j hj => hp j (List.mem_cons_of_mem _ hj))
      (fun j hj => hq j (List.mem_cons_of_mem _ hj))
      (fun j hj => hn j (List.mem_cons_of_mem _ hj))
    have hp' := hp i (List.mem_cons_self ..)
    have hq' := hq i (List.mem_cons_self ..)
    have hn' := hn i (List.mem_cons_self ..)
    cases a : p i <;> cases b : q i <;> cases c : f i <;>
      simp [a,b,c] at hp' hq' hn' ⊢ <;> omega

theorem events_passed (ys : Chain) (t : ℚ) :
    passed (events ys) t =
    (ys.filter fun j => decide (start j ≤ t)).length +
    (ys.filter fun j => decide (stop j ≤ t)).length := by
  simp [passed,events,List.filter_map,Function.comp_def]

theorem events_prior (ys : Chain) (t : ℚ) :
    prior (events ys) t =
    (ys.filter fun j => decide (start j < t)).length +
    (ys.filter fun j => decide (stop j < t)).length := by
  simp [prior,events,List.filter_map,Function.comp_def]

theorem live_length (hy : ys.Nodup) (t : ℚ) :
    (ys.filter fun i => decide (On i t)).length = (live ys t).card := by
  rw [← List.toFinset_card_of_nodup (hy.filter _)]
  exact congrArg Finset.card (by ext; simp)

theorem unit_variation (hm : Marked xs r ts m) (hx : xs.Nodup)
    (_hs : s ≤ t) (he : prior m s = prior m t) :
    passed (events (long m xs)) t ≤ passed (events (long m xs)) s + 4*r := by
  let ys := long m xs
  have far (i : Item) (hi : i ∈ ys) : start i ≤ s ∨ t < stop i := by
    obtain ⟨_,hb⟩ := mem_long.mp hi
    obtain ⟨u,hu⟩ := List.exists_mem_of_length_pos (by omega : 0 < (hits m i).length)
    obtain ⟨hu,ha⟩ := List.mem_filter.mp hu
    have hx : On i u := of_decide_eq_true ha
    by_cases h : start i ≤ s
    · exact .inl h
    · have h₁ := (lt_of_not_ge h).le.trans hx.1
      have h₂ : t ≤ u := le_of_not_gt (no_skip _ he hu h₁)
      exact .inr (h₂.trans_lt hx.2)
  have lh (u : ℚ) : (ys.filter fun i => decide (On i u)).length ≤ 2*r :=
    (live_length (show ys.Nodup from hx.filter _) u).le.trans (long_cap hm u)
  have h₁ := count_cover ys (fun i => decide (start i ≤ t)) (fun i => decide (start i ≤ s))
    (fun i => decide (On i t)) (by
      intro i hi h
      simpa only [decide_eq_true_iff] using
        ((far i hi).imp_right fun hh => (show On i t from ⟨of_decide_eq_true h,hh⟩)))
  have h₂ := count_cover ys (fun i => decide (stop i ≤ t)) (fun i => decide (stop i ≤ s))
    (fun i => decide (On i s)) (by
      intro i hi h
      simp only [decide_eq_true_iff] at h ⊢
      rcases le_or_gt (stop i) s with h' | h'
      · exact .inl h'
      exact .inr ⟨(far i hi).resolve_right (not_lt.mpr h),h'⟩)
  have hs' := lh s
  have ht' := lh t
  change passed (events ys) _ ≤ passed (events ys) _ + _
  rw [events_passed,events_passed]
  omega

def partials (ys : Chain) (a : Item) :=
  ys.filter fun j => decide (Touch j a ∧ (start a < start j ∨ stop j < stop a))

@[simp] theorem mem_partials {a : Item} :
    i ∈ partials ys a ↔ i ∈ ys ∧ Touch i a ∧ (start a < start i ∨ stop i < stop a) := by
  simp [partials]

theorem partial_count {a : Item} (ha : start a < stop a) :
    passed (events ys) (start a) + (partials ys a).length ≤ prior (events ys) (stop a) := by
  let enters := fun j => decide (start a < start j ∧ start j < stop a)
  let leaves := fun j => decide (start a < stop j ∧ stop j < stop a)
  have h₁ := count_joint ys (fun j => decide (start j ≤ start a)) enters
    (fun j => decide (start j < stop a))
    (fun j _ h => decide_eq_true (lt_of_le_of_lt (of_decide_eq_true h) ha))
    (fun j _ h => decide_eq_true (of_decide_eq_true h).2)
    (fun j _ h g => (of_decide_eq_true g).1.not_ge (of_decide_eq_true h))
  have h₂ := count_joint ys (fun j => decide (stop j ≤ start a)) leaves
    (fun j => decide (stop j < stop a))
    (fun j _ h => decide_eq_true (lt_of_le_of_lt (of_decide_eq_true h) ha))
    (fun j _ h => decide_eq_true (of_decide_eq_true h).2)
    (fun j _ h g => (of_decide_eq_true g).1.not_ge (of_decide_eq_true h))
  have h₃ : (partials ys a).length ≤ (ys.filter enters).length + (ys.filter leaves).length := by
    apply count_cover
    intro i _ h
    obtain ⟨ht,h|h⟩ := of_decide_eq_true h
    · exact .inl (decide_eq_true ⟨h,ht.1⟩)
    · exact .inr (decide_eq_true ⟨ht.2,h⟩)
  rw [events_passed,events_prior]
  omega

theorem partial_bound {a : Item} (ha : start a < stop a) (hb : 0 < b)
    (he : init m (events ys) b a = fin m (events ys) b a) :
    (partials ys a).length < b := by
  have hq : passed (events ys) (start a) / b = prior (events ys) (stop a) / b := congrArg Prod.snd he
  have ht := Nat.lt_mul_div_succ (prior (events ys) (stop a)) hb
  rw [← hq,mul_add,mul_one] at ht
  have hh := Nat.mul_div_le (passed (events ys) (start a)) b
  have hc := partial_count (ys := ys) ha
  omega

end DSA.Queue.Layer
