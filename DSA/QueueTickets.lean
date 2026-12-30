/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueLevels

@[expose] public section

namespace DSA.Queue.Layer
open Machine.Boxing Finset

/-! A ticket names either an output record or a row in the additional area.
At recursion depth n, rows 0 to 2r−1 are reused. The next n ranges are
paid for once per depth. Each range has a part for partial crossings
and a part for unmatched demands. -/

abbrev Ticket := List Out × ℕ
def redeem (o : Out) : Ticket := ([o],0)
def seat (k : ℕ) : Ticket := ([],k)
def fee (P : Plan) := (b P - 1) + blocks P * quota P
def capacity (P : Plan) (n : ℕ) := 2*r P + n * fee P
def reserve (P : Plan) (n : ℕ) := capacity P n + (b P-1)

def Valid (P : Plan) (n : ℕ) (xs : Chain) (i : Item) (t : Ticket) : Prop :=
  (∃ o ∈ listOut P n xs, t = redeem o ∧ Includes (job o) i) ∨
    ∃ k < capacity P n, t = seat k

def unpaired (P : Plan) (xs : Chain) (n : ℕ) (i : Item) :=
  reserve P n + (block P (cell P xs i) * quota P + (omission P xs i).idxOf i)

def matchesFor (P : Plan) (xs : Chain) (i : Item) :=
  (subsetLinks P xs i).filter fun e => decide (target e = i)

def grant (P : Plan) (xs : Chain) (n : ℕ) (i : Item) : Ticket :=
  let es := matchesFor P xs i
  if es.isEmpty then seat (unpaired P xs n i)
  else redeem (real P xs n i (es.headD ((0,0),i,i)))

def Granted (P : Plan) (xs : Chain) (n : ℕ) (i : Item) (t : Ticket) :=
  (∃ e ∈ subsetLinks P xs i, t = redeem (real P xs n i e) ∧ target e = i) ∨
  (t = seat (unpaired P xs n i) ∧ i ∈ omission P xs i)

variable {P : Plan} {xs : Chain} {i j : Item} {n : ℕ} {e f : Link} {o v : Out}
    {s t : Ticket} {k l : ℕ}

@[simp] theorem seat_eq : seat k = seat l ↔ k = l := by simp [seat]
@[simp] theorem redeem_eq : redeem o = redeem v ↔ o = v := by simp [redeem]
@[simp] theorem seat_ne : seat k ≠ redeem o := by simp [seat,redeem]
@[simp] theorem redeem_ne : redeem o ≠ seat k := by simp [seat,redeem]

theorem root_le (P : Plan) (n : ℕ) : 2*r P ≤ capacity P n :=
  Nat.le_add_right ..

theorem cap_reserve (P : Plan) (n : ℕ) : capacity P n ≤ reserve P n :=
  Nat.le_add_right ..

theorem cap_succ (P : Plan) (n : ℕ) :
    capacity P (n+1) = reserve P n + blocks P * quota P := by
  simp [capacity,reserve,fee,Nat.succ_mul,add_assoc]

theorem reserve_le (P : Plan) (n : ℕ) : reserve P n ≤ capacity P (n+1) :=
  by rw [cap_succ]; exact Nat.le_add_right ..

theorem Valid.next_level (h : Valid P n (next P xs) i t) : Valid P (n+1) xs i t := by
  rcases h with ⟨o,ho,rfl,hc⟩ | ⟨k,hk,rfl⟩
  · exact Or.inl ⟨_,by rw [listOut]; exact List.mem_append_right _ ho,rfl,hc⟩
  exact Or.inr ⟨_,(hk.trans_le (cap_reserve _ _)).trans_le (reserve_le _ _),rfl⟩

theorem Valid.level (ho : o ∈ level P xs n) (hc : Includes (job o) i) :
    Valid P (n+1) xs i (redeem o) :=
  Or.inl ⟨_,by rw [listOut]; exact List.mem_append_left _ ho,rfl,hc⟩

theorem head_mem {α : Type} {l : List α} (d : α) (h : ¬ l.isEmpty = true) :
    l.headD d ∈ l := by cases l <;> simp_all

theorem Good.granted (h : Good P xs) (hi : i ∈ short P xs) (n : ℕ) :
    Granted P xs n i (grant P xs n i) := by
  unfold grant
  dsimp only
  split
  next he =>
    right
    refine ⟨rfl,?_⟩
    have hu := (h.cover i).demands.mem_iff.mpr (cohort_mem hi)
    rcases List.mem_append.mp hu with hm | hm
    · exact hm
    obtain ⟨e,he',het⟩ := List.mem_map.mp hm
    have hh : e ∈ matchesFor P xs i := List.mem_filter.mpr ⟨he',decide_eq_true het⟩
    simp [List.isEmpty_iff.mp he] at hh
  next he =>
    obtain ⟨hu,hv⟩ := List.mem_filter.mp (head_mem ((0,0),i,i) he)
    exact Or.inl ⟨_,hu,rfl,of_decide_eq_true hv⟩

theorem Good.index_lt (h : Good P xs) (hi : i ∈ omission P xs i) :
    (omission P xs i).idxOf i < quota P :=
  (List.idxOf_lt_length_iff.mpr hi).trans_le (h.omitted i)

theorem Good.grant_valid (h : Good P xs) (hi : i ∈ short P xs) (ht : Granted P xs n i t) :
    Valid P (n+1) xs i t := by
  rcases ht with ⟨e,he,rfl,hg⟩ | ⟨rfl,hg⟩
  · apply Valid.level (List.mem_append_left _ (mem_ordinary.mpr ⟨_,hi,_,he,rfl⟩))
    have hv := (h.cover i).encloses _ he
    rw [hg] at hv
    exact hv
  refine Or.inr ⟨_,?_,rfl⟩
  rw [cap_succ,unpaired]
  apply Nat.add_lt_add_left
  have hh := Nat.mul_le_mul_right (quota P) (block_lt P (cell P xs i))
  rw [Nat.succ_mul] at hh
  exact (Nat.add_lt_add_left (h.index_lt hg) _).trans_le hh

theorem Good.grant_inj (h : Good P xs) (hi : i ∈ short P xs) (hj : j ∈ short P xs)
    (ht : Touch i j) (ha : Granted P xs n i t) (hb : Granted P xs n j t) : i = j := by
  rcases ha with ⟨e,he,rfl,ha⟩ | ⟨rfl,ha⟩ <;>
    rcases hb with ⟨f,hf,hu,hb⟩ | ⟨hu,hb⟩
  · have hh : source e = source f := congrArg owner (redeem_eq.mp hu)
    have h₁ := (mem_group.mp ((h.cover i).source_mem he)).2
    have h₂ := (mem_group.mp ((h.cover j).source_mem hf)).2
    rw [hh] at h₁
    have hl : subsetLinks P xs i = subsetLinks P xs j :=
      congrArg (fun c => links c (denom P)) (cohort_eq (h₁.symm.trans h₂))
    rw [← hl] at hf
    exact ha.symm.trans ((congrArg target
      (List.inj_on_of_nodup_map (h.cover i).supplies he hf hh)).trans hb)
  · exact (redeem_ne hu).elim
  · exact (seat_ne hu).elim
  obtain ⟨hc,hd⟩ := split_code (h.index_lt ha) (h.index_lt hb)
    (Nat.add_left_cancel (seat_eq.mp hu))
  have hl : omission P xs i = omission P xs j :=
    congrArg (fun c => lost c (denom P))
      (cohort_eq (shared_block h.pos h.nodup h.sound hi hj ht hc))
  rw [← hl] at hd
  exact (List.idxOf_inj ha).mp hd

end DSA.Queue.Layer
