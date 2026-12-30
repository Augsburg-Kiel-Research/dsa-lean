/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMSortCost
public import DSA.NearRank

@[expose] public section

/-!
# One scan produces ranks for both endpoint types

The counter b is the index of the first record tied with the
current one. The index jumps by the whole multiplicity on a change.
-/
namespace DSA.RAM.Network
open Finset

variable {α : Type} (v : α → ℚ)

def scan (pos b : ℕ) : List α → List (α × ℕ)
  | [] => []
  | [x] => [(x,b)]
  | x :: y :: xs =>
    (x,b) :: scan (pos+1) (if v x < v y then pos+1 else b) (y::xs)

theorem scan_items (xs : List α) (pos b : ℕ) : (scan v pos b xs).map Prod.fst = xs := by
  induction xs generalizing pos b with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => rw [scan,List.map_cons,ih]

variable {v} {xs : List α}

theorem scan_spec (h : ordered v xs) (r : α → ℕ) (pos b : ℕ)
    (hu : ∀ i ∈ xs, r i = if below v (v i) xs = 0 then b else pos+below v (v i) xs) :
    scan v pos b xs = xs.map (fun i => (i,r i)) := by
  induction xs generalizing pos b with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hl,hr⟩ := cons_order.mp h
    have hz : below v (v x) (x::xs) = 0 := none_below (by simpa using hl)
    have hx : r x = b := by simpa [hz] using hu x (by simp)
    cases xs with
    | nil => simp [scan,hx]
    | cons y ys =>
      rw [scan,List.map_cons,hx]
      congr 1
      apply ih hr
      intro i hi
      have hy : v y ≤ v i := by
        rcases List.mem_cons.mp hi with rfl|hi
        · exact le_rfl
        · exact (cons_order.mp hr).1 _ hi
      have hxy := hl y (by simp)
      rw [hu i (List.mem_cons_of_mem _ hi),count_cons]
      rcases hy.eq_or_lt with he|he
      · have ht : below v (v i) (y::ys) = 0 := by
          rw [← he]
          exact none_below (by simpa using (cons_order.mp hr).1)
        rw [ht,← he]
        split <;> simp
      · have ht := positive_below (xs := y::ys) (by simp : y ∈ y::ys) he
        rw [ite_eq_left (hxy.trans_lt he),ite_eq_right (Nat.succ_ne_zero _),ite_eq_right ht.ne']
        omega

variable [Fintype α] [DecidableEq α]

theorem count_rank (v : α → ℚ) (hn : xs.Nodup) (hc : ∀ i, i ∈ xs) (i : α) :
    below v (v i) xs = Near.rank v i := by
  unfold below Near.rank
  rw [← List.toFinset_card_of_nodup (hn.filter _)]
  congr 1
  ext j
  simp [hc j]

def rankRecords (v : α → ℚ) (xs : List α) :=
  scan v 0 0 (sort v (xs.length.log2+1) xs)

theorem rank_records (v : α → ℚ) (hn : xs.Nodup) (hc : ∀ i, i ∈ xs) :
    (rankRecords v xs).Perm (xs.map fun i => (i,Near.rank v i)) := by
  let k := xs.length.log2+1
  have hp := sort_perm v k xs
  have hs : ordered v (sort v k xs) := sort_order v Nat.lt_log2_self.le
  unfold rankRecords
  have he (i : α) (_ : i ∈ sort v k xs) : Near.rank v i =
      if below v (v i) (sort v k xs) = 0 then 0 else 0 + below v (v i) (sort v k xs) := by
    rw [count_perm _ hp,count_rank v hn hc]
    split <;> simp_all only [zero_add]
  rw [scan_spec hs (Near.rank v) _ _ he]
  exact hp.map _

end DSA.RAM.Network
