/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueTickets

@[expose] public section

namespace DSA.Queue.Layer
open Machine.Boxing Finset

/-! On returning from a subproblem, inspect the long requests touching the
child window whose row was assigned by the recursive call. In case of a
collision, replace the row by the replica of a covering request or the
reserve row of a partially crossing request. -/

def offset (P : Plan) (xs : Chain) (n : ℕ) (a j : Item) :=
  capacity P n + (partials (lengthy P xs) a).idxOf j

def patch (P : Plan) (xs : Chain) (n : ℕ) (a j : Item) :=
  if full a j then redeem (replica n a j) else seat (offset P xs n a j)

def isSeat (t : Ticket) (c : ℕ) := t.1.isEmpty && decide (t.2 = c)

@[simp] theorem isSeat_iff (t : Ticket) (c : ℕ) : isSeat t c = true ↔ t = seat c := by
  cases t
  simp [isSeat,seat]

def hitsSeat (P : Plan) (xs : Chain) (a : Item) (t : Ticket) :=
  (lengthy P xs).filter fun j => decide (Touch j a) && isSeat t (paint P xs j)

def adjust (P : Plan) (xs : Chain) (n : ℕ) (a : Item) (t : Ticket) :=
  let cs := hitsSeat P xs a t
  if cs.isEmpty then t else patch P xs n a (cs.headD a)

def Patched (P : Plan) (xs : Chain) (n : ℕ) (a j : Item) (u : Ticket) :=
  (Includes j a ∧ u = redeem (replica n a j)) ∨
    (j ∈ partials (lengthy P xs) a ∧ u = seat (offset P xs n a j))

def Adjusted (P : Plan) (xs : Chain) (n : ℕ) (a : Item) (t u : Ticket) :=
  (t = u ∧ ∀ j ∈ lengthy P xs, Touch j a → u ≠ seat (paint P xs j)) ∨
    (∃ j ∈ lengthy P xs, t = seat (paint P xs j) ∧ Patched P xs n a j u)

variable {P : Plan} {xs : Chain} {a i j k : Item} {n : ℕ} {o : Out}
    {s t u : Ticket}

theorem adjusted (P : Plan) (xs : Chain) (n : ℕ) (a : Item) (t : Ticket) :
    Adjusted P xs n a t (adjust P xs n a t) := by
  unfold adjust
  dsimp only
  split
  next he =>
    refine Or.inl ⟨rfl,fun j hj ht hg => ?_⟩
    have hh : j ∈ hitsSeat P xs a t := by
      simp only [hitsSeat,List.mem_filter,Bool.and_eq_true,decide_eq_true_iff,isSeat_iff]
      exact ⟨hj,ht,hg⟩
    simp [List.isEmpty_iff.mp he] at hh
  next he =>
    obtain ⟨hu,hv⟩ := List.mem_filter.mp (head_mem a he)
    simp only [Bool.and_eq_true,decide_eq_true_iff,isSeat_iff] at hv
    obtain ⟨ht,hg⟩ := hv
    refine Or.inr ⟨_,hu,hg,?_⟩
    unfold patch
    split
    next h =>
      simp only [full,decide_eq_true_iff] at h
      exact Or.inl ⟨h,rfl⟩
    next h =>
      simp only [full,decide_eq_true_iff,not_and_or,not_le] at h
      exact Or.inr ⟨mem_partials.mpr ⟨hu,ht,h⟩,rfl⟩

theorem Good.offset_lt (h : Good P xs) (hi : i ∈ next P xs)
    (hj : j ∈ partials (lengthy P xs) (window P xs i)) :
    offset P xs n (window P xs i) j < reserve P n := by
  apply Nat.add_lt_add_left
  have hh := (List.idxOf_lt_length_iff.mpr hj).trans_le (Nat.le_sub_one_of_lt
    (win_partial h.sound hi))
  exact hh

theorem Good.adjust_valid (h : Good P xs) (hi : i ∈ next P xs)
    (ht : Valid P n (next P xs) i t) (ha : Adjusted P xs n (window P xs i) t u) :
    Valid P (n+1) xs i u := by
  rcases ha with ⟨rfl,_⟩ | ⟨j,hj,_,(⟨hc,rfl⟩ | ⟨hc,rfl⟩)⟩
  · exact ht.next_level
  · apply Valid.level (List.mem_append_right _ (mem_copies.mpr ⟨_,hi,_,hj,hc,rfl⟩))
    exact win_mem hi
  exact Or.inr ⟨_,(h.offset_lt hi hc).trans_le (reserve_le _ _),rfl⟩

theorem Patched.inj (h : Patched P xs n a i u) (g : Patched P xs n a j u) : i = j := by
  rcases h with ⟨_,rfl⟩ | ⟨hi,rfl⟩ <;> rcases g with ⟨_,hu⟩ | ⟨_,hu⟩
  · exact congrArg owner (redeem_eq.mp hu)
  · exact (redeem_ne hu).elim
  · exact (seat_ne hu).elim
  exact (List.idxOf_inj hi).mp (Nat.add_left_cancel (seat_eq.mp hu))

theorem Good.patch_new (h : Good P xs) (ht : Valid P n (next P xs) i t)
    (ha : Patched P xs n a j t) : False := by
  rcases ht with ⟨o,ho,rfl,_⟩ | ⟨l,hl,rfl⟩ <;> rcases ha with ⟨_,hu⟩ | ⟨_,hu⟩
  · have hh := ((h.sub (next_sub _ _)).catalog n).bound o ho
    exact hh.level.ne (congrArg (fun z => (key z).1) (redeem_eq.mp hu))
  · exact (redeem_ne hu).elim
  · exact (seat_ne hu).elim
  rw [seat_eq.mp hu] at hl
  exact hl.not_ge (Nat.le_add_right ..)

theorem Good.adjust_inj (h : Good P xs) (hi : i ∈ next P xs) (hj : j ∈ next P xs)
    (ht : Touch i j) (hs : Valid P n (next P xs) i s) (hv : Valid P n (next P xs) j t)
    (ha : Adjusted P xs n (window P xs i) s u) (hb : Adjusted P xs n (window P xs j) t u) :
    s = t := by
  rw [win_touch hi hj ht] at ha
  rcases ha with ⟨rfl,_⟩ | ⟨a,_,rfl,ha⟩ <;> rcases hb with ⟨he,_⟩ | ⟨b,_,he,hb⟩
  · exact he.symm
  · exact (h.patch_new hs hb).elim
  · subst u
    exact (h.patch_new hv ha).elim
  rw [ha.inj hb,he]

theorem Adjusted.not_long (ha : Adjusted P xs n (window P xs i) s (seat (paint P xs j)))
    (h : Good P xs) (hi : i ∈ next P xs) (hj : j ∈ lengthy P xs) (ht : Touch i j) : False := by
  rcases ha with ⟨_,hh⟩ | ⟨a,_,_,(⟨_,hu⟩ | ⟨_,hu⟩)⟩
  · exact hh _ hj ⟨ht.2.trans_le (win_mem hi).2,(win_mem hi).1.trans_lt ht.1⟩ rfl
  · exact (seat_ne hu).elim
  have hb := (paint_ok P h.sound h.positive h.tagged).bound j hj
  rw [seat_eq.mp hu] at hb
  exact hb.not_ge ((root_le _ _).trans (Nat.le_add_right ..))

theorem Granted.not_long (ha : Granted P xs n i (seat (paint P xs j))) (h : Good P xs)
    (hj : j ∈ lengthy P xs) : False := by
  rcases ha with ⟨_,_,hu,_⟩ | ⟨hu,_⟩
  · exact (seat_ne hu).elim
  have hb := (paint_ok P h.sound h.positive h.tagged).bound j hj
  rw [seat_eq.mp hu] at hb
  exact hb.not_ge (((root_le _ _).trans (cap_reserve _ _)).trans (Nat.le_add_right ..))

theorem Good.grant_old (h : Good P xs) (ha : Granted P xs n i t)
    (ht : Valid P n (next P xs) j t) : False := by
  rcases ht with ⟨o,ho,rfl,_⟩ | ⟨l,hl,rfl⟩ <;> rcases ha with ⟨_,_,hu,_⟩ | ⟨hu,_⟩
  · have hh := ((h.sub (next_sub _ _)).catalog n).bound o ho
    exact hh.level.ne (congrArg (fun z => (key z).1) (redeem_eq.mp hu))
  · exact (redeem_ne hu).elim
  · exact (seat_ne hu).elim
  rw [seat_eq.mp hu] at hl
  exact hl.not_ge ((cap_reserve _ _).trans (Nat.le_add_right ..))

theorem Good.grant_adjust (h : Good P xs) (hj : j ∈ next P xs) (ha : Granted P xs n i u)
    (ht : Valid P n (next P xs) j t) (hb : Adjusted P xs n (window P xs j) t u) : False := by
  rcases hb with ⟨rfl,_⟩ | ⟨k,_,_,hb⟩
  · exact h.grant_old ha ht
  rcases hb with ⟨_,rfl⟩ | ⟨hk,rfl⟩ <;> rcases ha with ⟨_,_,hu,_⟩ | ⟨hu,_⟩
  · exact Nat.zero_ne_add_one _ (congrArg (fun z => (key z).2.1) (redeem_eq.mp hu))
  · exact (redeem_ne hu).elim
  · exact (seat_ne hu).elim
  have hm := h.offset_lt (n := n) hj hk
  rw [seat_eq.mp hu] at hm
  exact hm.not_ge (Nat.le_add_right ..)

end DSA.Queue.Layer
