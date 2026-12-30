/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueLift

@[expose] public section

namespace DSA.Queue.Layer
open Machine.Boxing Finset

/-! A recursive ticket admits every required original lifetime and no two
overlapping requests receive the same ticket. In particular this gives
an integral reconstruction for every packing of the catalog. -/

def issue (P : Plan) (xs : Chain) (n : ℕ) (i : Item) (t : Ticket) : Ticket :=
  if i ∈ lengthy P xs then seat (paint P xs i)
  else if i ∈ short P xs then grant P xs n i
  else adjust P xs n (window P xs i) t

def resolve (P : Plan) : ℕ → Chain → Item → Ticket
  | 0, _, _ => seat 0
  | n+1, xs, i => issue P xs n i (resolve P n (next P xs) i)

def Issued (P : Plan) (xs : Chain) (n : ℕ) (i : Item) (t : Ticket) : Prop :=
  (i ∈ lengthy P xs ∧ t = seat (paint P xs i)) ∨
  (i ∈ short P xs ∧ Granted P xs n i t) ∨
  (i ∈ next P xs ∧ Valid P n (next P xs) i (resolve P n (next P xs) i) ∧
    Adjusted P xs n (window P xs i) (resolve P n (next P xs) i) t)

structure Allocation (P : Plan) (n : ℕ) (xs : Chain) : Prop where
  valid : ∀ i ∈ xs, Valid P n xs i (resolve P n xs i)
  sep : ∀ i ∈ xs, ∀ j ∈ xs, Touch i j → resolve P n xs i = resolve P n xs j → i = j

variable {P : Plan} {xs : Chain} {i j : Item} {n : ℕ} {t : Ticket}

theorem Good.issued (h : Good P xs) (ha : Allocation P n (next P xs)) (hi : i ∈ xs) :
    Issued P xs n i (resolve P (n+1) xs i) := by
  rw [resolve,issue]
  split
  next hl => exact .inl ⟨hl,rfl⟩
  next hl =>
    split
    next hs => exact .inr (.inl ⟨hs,h.granted hs _⟩)
    next hs =>
      have hn := ((stages P hi).resolve_left hl).resolve_left hs
      exact .inr (.inr ⟨hn,ha.valid _ hn,adjusted ..⟩)

theorem Good.allocation_step (h : Good P xs) (ha : Allocation P n (next P xs)) :
    Allocation P (n+1) xs := by
  have hc := paint_ok P h.sound h.positive h.tagged
  constructor
  · intro i hi
    suffices ∀ t, Issued P xs n i t → Valid P (n+1) xs i t from this _ (h.issued ha hi)
    rintro t (⟨hl,rfl⟩ | ⟨hs,hg⟩ | ⟨hn,hv,ha⟩)
    · exact .inr ⟨_,(hc.bound _ hl).trans_le (root_le _ _),rfl⟩
    · exact h.grant_valid hs hg
    exact h.adjust_valid hn hv ha
  · intro i hi j hj ht he
    have hu := h.issued ha hi
    rw [he] at hu
    suffices ∀ t, Issued P xs n i t → Issued P xs n j t → i = j from this _ hu (h.issued ha hj)
    rintro t (⟨hl,rfl⟩ | ⟨hs,hg⟩ | ⟨hn,hv,hb⟩) (⟨hl',he'⟩ | ⟨hs',hg'⟩ | ⟨hn',hv',hb'⟩)
    · exact hc.sep _ hl _ hl' ht (seat_eq.mp he')
    · exact (hg'.not_long h hl).elim
    · exact (hb'.not_long h hn' hl ht.symm).elim
    · subst t
      exact (hg.not_long h hl').elim
    · exact h.grant_inj hs hs' ht hg hg'
    · exact (h.grant_adjust hn' hg hv' hb').elim
    · subst t
      exact (hb.not_long h hn hl' ht).elim
    · exact (h.grant_adjust hn hg' hv hb).elim
    exact ha.sep _ hn _ hn' ht (h.adjust_inj hn hn' ht hv hv' hb hb')

theorem Good.enough (h : Good P xs) (hn : Cap xs (n*(r P+1))) : Allocation P n xs := by
  induction n generalizing xs with
  | zero =>
    have hempty (i) (hi : i ∈ xs) : False := by
      have hh := Finset.card_pos.mpr
        (show (live xs (start i)).Nonempty from ⟨i,mem_live.mpr ⟨hi,le_rfl,h.sound _ hi⟩⟩)
      simpa using hh.trans_le (hn _)
    exact ⟨fun i hi => (hempty i hi).elim,fun i hi => (hempty i hi).elim⟩
  | succ n ih =>
    have hh := depth P h.nodup hn
    rw [Nat.succ_mul,Nat.add_sub_cancel] at hh
    exact h.allocation_step (ih (h.sub (next_sub _ _)) hh)

theorem Good.allocation (h : Good P xs) : Allocation P P.1 xs :=
  h.enough (fun t => (h.cap t).trans (Nat.lt_mul_div_succ _ h.pos).le)

theorem budget (P : Plan) : capacity P P.1 * P.1 ≤ 4 * P.2 := by
  have h₀ : r P * P.1 ≤ P.2 := Nat.div_mul_le_self ..
  have h₁ : (b P - 1) * P.1 ≤ r P := by
    rw [b,Nat.add_sub_cancel]
    exact Nat.div_mul_le_self ..
  have h₂ : quota P * denom P ≤ P.2 := Nat.div_mul_le_self ..
  have hp := (Nat.mul_le_mul_right P.1 h₁).trans h₀
  calc
    _ = 2 * (r P * P.1) + (b P-1)*P.1*P.1 + quota P * denom P := by
      unfold capacity fee denom
      ring
    _ ≤ 2 * P.2 + P.2 + P.2 := Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left _ h₀) hp) h₂
    _ = _ := by ring

end DSA.Queue.Layer
