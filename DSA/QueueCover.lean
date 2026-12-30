/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueLinks

@[expose] public section

/-!
# An ordered cover by a monotone transversal

The feasible endpoint pairs for a match form a rectangle. Within each
key, no two rectangles force opposite orders. To realize a monotone
transversal, move each start right past all supplier starts whose end
lies strictly below the requested end. Then enlarge the end to include
every requested end with a strictly earlier chosen start.

The chain construction needs neither rank padding nor a separate
matching algorithm. For loss 1/Q and N inputs it uses at most
2Q(1+⌊log₂ N⌋) queues. The common slot is used later to charge the loss.
-/

namespace DSA.Queue
open Machine Machine.Boxing

def prior (i j : Link) := decide (i.1 = j.1) && decide ((source j).1.2.1 < (target i).1.2.1)

def left (es : List Link) (i : Link) :=
  ((es.filter (prior i)).map fun j => (source j).1.1).foldl max (source i).1.1

def earlier (es : List Link) (i j : Link) := decide (i.1 = j.1) && decide (left es j < left es i)

def right (es : List Link) (i : Link) :=
  ((es.filter (earlier es i)).map fun j => (target j).1.2.1).foldl max (target i).1.2.1

def enlarged (es : List Link) (i : Link) : Item :=
  ((left es i,right es i,(target i).1.2.2),(target i).2)

variable {es : List Link} {e f : Link} {Q : ℕ} {xs : Chain}

theorem left_le (es : List Link) (e : Link) (u : ℚ) :
    left es e ≤ u ↔ (source e).1.1 ≤ u ∧
      ∀ j ∈ es, e.1 = j.1 → (source j).1.2.1 < (target e).1.2.1 → (source j).1.1 ≤ u := by
  simp [left,fold_max_le,prior]

theorem right_le (es : List Link) (e : Link) (u : ℚ) :
    right es e ≤ u ↔ (target e).1.2.1 ≤ u ∧
      ∀ j ∈ es, e.1 = j.1 → left es j < left es e → (target j).1.2.1 ≤ u := by
  simp [right,fold_max_le,earlier]

theorem start_bounds (he : e ∈ links xs Q) :
    (source e).1.1 ≤ left (links xs Q) e ∧ left (links xs Q) e ≤ (target e).1.1 := by
  refine ⟨((left_le _ _ _).mp le_rfl).1,(left_le _ _ _).mpr ⟨(located he).lower,?_⟩⟩
  intro j hj hk hl
  exact le_of_not_gt fun h => no_cross he hj hk ⟨h,hl⟩

theorem ordered_left (he : e ∈ es) (hk : e.1 = f.1)
    (h : (source e).1.2.1 < (target f).1.2.1) (ha : (target e).1.2.1 ≤ (source e).1.2.1) :
    left es e ≤ left es f := by
  have hh := ((left_le es f _).mp le_rfl).2
  exact (left_le es e _).mpr ⟨hh _ he hk.symm h,
    fun j hj hjk hl => hh j hj (hk.symm.trans hjk) (hl.trans (ha.trans_lt h))⟩

theorem stop_bounds (he : e ∈ links xs Q) :
    (target e).1.2.1 ≤ right (links xs Q) e ∧ right (links xs Q) e ≤ (source e).1.2.1 := by
  refine ⟨((right_le _ _ _).mp le_rfl).1,(right_le _ _ _).mpr ⟨(located he).upper,?_⟩⟩
  intro j _ hk hl
  exact le_of_not_gt fun h => hl.not_ge (ordered_left he hk h (located he).upper)

theorem ordered_right (he : e ∈ es) (hk : e.1 = f.1) (hl : left es e < left es f) :
    right es e ≤ right es f := by
  have hh := ((right_le es f _).mp le_rfl).2
  exact (right_le es e _).mpr ⟨hh _ he hk.symm hl,
    fun j hj hjk ht => hh j hj (hk.symm.trans hjk) (ht.trans hl)⟩

def Includes (i j : Item) := i.1.1 ≤ j.1.1 ∧ j.1.2.1 ≤ i.1.2.1

def Same (xs : Chain) := ∀ i ∈ xs, ∀ j ∈ xs, i.1.2.2 = j.1.2.2

structure Cover (xs : Chain) (Q : ℕ) (es : List Link) (omitted : Chain) : Prop where
  demands : (omitted ++ es.map target).Perm xs
  supplies : (es.map source).Nodup
  from_input : es.map source ⊆ xs
  loss : Q * omitted.length ≤ xs.length
  keys : ∀ e ∈ es, e.1.1 ≤ xs.length.log2 ∧ e.1.2 < 2 * Q
  encloses : ∀ e ∈ es, Includes (enlarged es e) (target e)
  supplied : ∀ e ∈ es, Includes (source e) (enlarged es e)
  ordered : ∀ e ∈ es, ∀ f ∈ es, e.1 = f.1 →
    (enlarged es e).1.1 < (enlarged es f).1.1 → (enlarged es e).1.2.1 ≤ (enlarged es f).1.2.1

theorem cover (hx : xs.Nodup) (hQ : 0 < Q) : Cover xs Q (links xs Q) (lost xs Q) := by
  refine ⟨target_perm hx Q,source_nodup hx Q,
    (supply_sub _ _ _).subset.trans (chains_perm hx).subset,lost_le hx Q,?_,?_,?_,?_⟩
  · intro e he
    have hc := located he
    exact ⟨hc.small,hc.color.trans_lt (bin_lt hQ _ _ _)⟩
  · exact fun _ he => ⟨(start_bounds he).2,(stop_bounds he).1⟩
  · exact fun _ he => ⟨(start_bounds he).1,(stop_bounds he).2⟩
  · exact fun _ he _ _ hk hl => ordered_right he hk hl

variable {om : Chain}

theorem Cover.target_mem (h : Cover xs Q es om) (he : e ∈ es) : target e ∈ xs :=
  h.demands.mem_iff.mp (List.mem_append_right _ (List.mem_map_of_mem he))

theorem Cover.source_mem (h : Cover xs Q es om) (he : e ∈ es) : source e ∈ xs :=
  h.from_input (List.mem_map_of_mem he)

theorem Cover.height (h : Cover xs Q es om) (hh : Same xs) (he : e ∈ es) :
    (enlarged es e).1.2.2 = (source e).1.2.2 :=
  hh _ (h.target_mem he) _ (h.source_mem he)

theorem Cover.nonempty (h : Cover xs Q es om) (hne : xs ≠ []) (hQ : 2 ≤ Q) : es ≠ [] := by
  intro he
  have hs := h.demands.length_eq
  simp [he] at hs
  have hl := (Nat.mul_le_mul_right om.length hQ).trans h.loss
  have hp := List.length_pos_iff.mpr hne
  omega

end DSA.Queue
