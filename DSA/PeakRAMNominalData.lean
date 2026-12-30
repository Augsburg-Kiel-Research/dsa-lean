/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMNominalPrint

@[expose] public section

namespace DSA.RAM.Peak.Nominal
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

/-! A nominal record is either a box or one surviving individual.
All boxes precede individuals. Within each part identifiers are dense.
The zero height marker comes from the earlier screening pass. -/

variable {n b N i j : ℕ}

def kept (h : Fin n → ℕ) (i : ℕ) :=
  Finset.univ.filter fun k : Fin n => k.val < i ∧ h k ≠ 0

def before (h : Fin n → ℕ) (i : ℕ) := (kept h i).card

theorem before_zero (h : Fin n → ℕ) : before h 0 = 0 := by simp [before,kept]

theorem before_mono (h : Fin n → ℕ) (hl : i ≤ j) : before h i ≤ before h j := by
  apply Finset.card_le_card
  intro k hk
  simp only [kept,Finset.mem_filter,Finset.mem_univ,true_and] at *
  exact ⟨hk.1.trans_le hl,hk.2⟩

theorem before_next (h : Fin n → ℕ) (hi : i < n) :
    before h (i+1) = before h i + if h ⟨i,hi⟩ = 0 then 0 else 1 := by
  have he (k : Fin n) : k.val < i+1 ↔ k = ⟨i,hi⟩ ∨ k.val < i := by rw [← Fin.val_inj];dsimp;omega
  by_cases hx : h ⟨i,hi⟩ = 0
  · have hh : kept h (i+1) = kept h i := by
      ext k
      simp only [kept,Finset.mem_filter,Finset.mem_univ,true_and,he]
      by_cases hg : k = ⟨i,hi⟩ <;> simp [hg,hx]
    simp [before,hh,hx]
  have hh : kept h (i+1) = insert ⟨i,hi⟩ (kept h i) := by
    ext k
    simp only [kept,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,he]
    by_cases hg : k = ⟨i,hi⟩ <;> simp [hg,hx]
  rw [before,hh,Finset.card_insert_of_notMem (by simp [kept]),ite_eq_right hx]
  rfl

theorem before_strict (h : Fin n → ℕ) (i : Fin n) (hi : h i ≠ 0) (hj : i.val < j) :
    before h i.val < before h j := by
  have := before_mono h (show i.val+1 ≤ j from hj)
  rw [before_next h i.isLt,ite_eq_right hi] at this
  exact this

structure Table (n b N : ℕ) where
  w : ℕ
  p : ℕ
  D : ℕ
  q : ℕ
  boxHeight : ℕ
  l : Fin n → ℕ
  r : Fin n → ℕ
  h : Fin n → ℕ
  boxL : Fin b → ℕ
  boxR : Fin b → ℕ
  owner : Fin n → ℕ
  num : Fin n → ℕ
  den : Fin n → ℕ
  left : Fin N → ℕ
  right : Fin N → ℕ
  height : Fin N → ℕ

namespace Table

def next (F : Table n b N) (i : ℕ) := b + before F.h i

structure Correct (F : Table n b N) : Prop where
  scale : 0 < F.w
  final : F.next n = N
  size : N ≤ n
  id : ∀ i, F.owner i < N
  single : ∀ i, F.h i ≠ 0 → F.owner i = F.next i.val ∧ F.num i = 0 ∧ F.den i = 1
  box : ∀ (k : Fin N) (hk : k.val < b), F.left k = F.boxL ⟨k.val,hk⟩ ∧
    F.right k = F.boxR ⟨k.val,hk⟩ ∧ F.height k = F.boxHeight
  rest : ∀ k : Fin N, b ≤ k.val → ∃ i : Fin n,
    F.h i ≠ 0 ∧ k.val = F.next i.val ∧
    F.left k = F.l i ∧ F.right k = F.r i ∧ F.height k = F.h i
  endpoints : ∀ k, F.left k < 2*n ∧ F.right k < 2*n

structure Room (F : Table n b N) (B : ℕ) : Prop extends F.Correct where
  count : 2*n+1 ≤ B
  heights : ∀ k, F.height k ≤ B
  offsets : ∀ i, F.num i ≤ B ∧ F.den i ≤ B

structure Input (F : Table n b N) (s : Mem) : Prop where
  boxes : s 5 = b
  jobs : s 10 = n
  scale : s 60 = F.w
  common : s 61 = F.boxHeight
  peak : s 62 = F.p
  degree : s 63 = F.D
  reciprocal : s 64 = F.q
  starts : ∀ i : Fin n, s (loc 3 i.val) = F.w * F.l i
  stops : ∀ i : Fin n, s (loc 4 i.val) = F.w * F.r i
  code : ∀ i : Fin n, s (loc 31 i.val) = F.h i
  first : ∀ k : Fin b, s (loc 12 k.val) = F.w * F.boxL k
  last : ∀ k : Fin b, s (loc 13 k.val) = F.w * F.boxR k
  inverse : ∀ i : Fin n, F.h i = 0 →
    s (loc 9 i.val) = F.owner i ∧ s (loc 11 i.val) = F.num i ∧ s (loc 10 i.val) = F.den i

variable {F : Table n b N} {B : ℕ} {m t : Mem}

theorem Correct.next_le (v : F.Correct) (hi : i ≤ n) : F.next i ≤ N :=
  (Nat.add_le_add_left (before_mono F.h hi) _).trans_eq v.final

theorem Correct.boxes (v : F.Correct) : b ≤ N :=
  (Nat.le_add_right _ _).trans_eq v.final

theorem Room.jobs (v : F.Room B) : n ≤ B := by have := v.count;omega

theorem Room.length (v : F.Room B) : N ≤ B := v.size.trans v.jobs

theorem Room.boxes (v : F.Room B) : b ≤ B := v.toCorrect.boxes.trans v.length

theorem Input.preserve (h : F.Input m) (hr : ∀ j < 65, t j = m j)
    (hc : ∀ d, d ≤ 14 ∨ d = 31 → ∀ i, t (loc d i) = m (loc d i)) : F.Input t := by
  refine ⟨(hr _ (by decide)).trans h.boxes,(hr _ (by decide)).trans h.jobs,
    (hr _ (by decide)).trans h.scale,(hr _ (by decide)).trans h.common,
    (hr _ (by decide)).trans h.peak,(hr _ (by decide)).trans h.degree,
    (hr _ (by decide)).trans h.reciprocal,?_,?_,?_,?_,?_,?_⟩
  · exact fun i => (hc _ (by decide) _).trans (h.starts i)
  · exact fun i => (hc _ (by decide) _).trans (h.stops i)
  · exact fun i => (hc _ (by decide) _).trans (h.code i)
  · exact fun i => (hc _ (by decide) _).trans (h.first i)
  · exact fun i => (hc _ (by decide) _).trans (h.last i)
  intro i hi
  rw [hc _ (by decide),hc _ (by decide),hc _ (by decide)]
  exact h.inverse i hi

theorem Input.register (h : F.Input m) (x : ℕ) (hi : 65 ≤ i) (hj : i < 128) :
    F.Input (write m i x) :=
  h.preserve (fun _ _ => write_ne (by omega) _ _) (fun _ _ _ => write_ne (by unfold loc;omega) _ _)

theorem Input.column (h : F.Input m) (j x : ℕ) (hi : 15 ≤ i) (hj : i < 31) :
    F.Input (write m (loc i j) x) :=
  h.preserve (fun _ _ => write_ne (by unfold loc;omega) _ _)
    (fun _ _ _ => write_ne (by unfold loc;omega) _ _)

end Table

end DSA.RAM.Peak.Nominal
