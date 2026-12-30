/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Decode
public import Mathlib.Order.Fin.Basic

@[expose] public section

namespace DSA.Hardness.Address

open Ranks

/-!
# Recovering the rank data from room occupancy

Each trace describes the two ordinary roles of one pair in all regular
rooms. Its checkpoint clock can be local to that pair. For instance, a
triple comparison and a coordinate comparison can refer to the same
physical checkpoint with different local indices. The input consists
of occupancy bounds, the placement of a single batch per pair, and the
order of the checkpoints. It does not prescribe the ranks in the middle.
-/

/-- Three requests continue through the change. The old one departs
at offset `stop`, and the new one arrives at offset `start`. Count each
request only at its minimum height, using half-open lifetimes. -/
def Change (U stop start : ℕ) : Prop :=
  ∀ t : ℕ, 3 * (U-1) + (if t < stop then U-1 else 0) +
    (if start ≤ t then U-1 else 0) ≤ 4 * U

/-- At the comparison checkpoint two roles are normal, one has
grown by `a`, and the other has shrunk by `b`. -/
def Compare (U a b : ℕ) : Prop :=
  2 * U + (U+a) + (U-b) ≤ 4 * U

variable {U m L q : ℕ} {Room : Type*}

theorem Change.order {stop start : ℕ} (h : Change U stop start)
    (hU : 6 ≤ U) : stop ≤ start := by
  by_contra! hlt
  have hh := h start
  rw [ite_eq_left hlt, ite_eq_left le_rfl] at hh
  omega

theorem Compare.le {a b : ℕ} (h : Compare U a b) : a ≤ b := by
  unfold Compare at h
  omega

/-- Rank readings of a pair between class changes. Extend both
readings constantly at the end. Each step is an ordinary change
on the relevant side, or keeps that side unchanged. `anchor` is
the first checkpoint used to read off the common rank. -/
structure Pair (Room : Type*) (U m L : ℕ) where
  x : ℕ → Room → Fin m
  y : ℕ → Room → Fin m
  advancing : ∀ t r, Change U (x t r).val (x (t+1) r).val
  receding : ∀ t r, Change U (m-1-(y t r).val) (m-1-(y (t+1) r).val)
  left : ℕ → ℕ
  right : ℕ → ℕ
  anchor : ℕ
  finish : ℕ
  before : ∀ j < L, left j ≤ anchor
  after : ∀ j < L, anchor ≤ right j
  ends : anchor ≤ finish
  left_order : ∀ i j, i < j → j < L → left i ≤ left j
  right_order : ∀ i j, i < j → j < L → right j ≤ right i
  left_load : ∀ r j, j < L → Compare U
    (digit (y (left j) r).val (L-(j+1))) (digit (x (left j) r).val (L-(j+1)))
  right_load : ∀ r j, j < L → Compare U
    (digit (x (right j) r).val (L-(j+1))) (digit (y (right j) r).val (L-(j+1)))
  owner : Fin m → Option Room
  placed : ∀ r, owner (x anchor r) = some r

namespace Pair

variable (p : Pair Room U m L)

def rank := p.x p.anchor

def Middle (t : ℕ) : Prop := p.anchor ≤ t ∧ ∀ j < L, t ≤ p.right j

theorem injective : Function.Injective p.rank := by
  intro r s e
  apply Option.some.inj
  rw [← p.placed r, ← p.placed s]
  exact congrArg p.owner e

theorem increasing (hU : 6 ≤ U) (r : Room) :
    Monotone (fun t => (p.x t r).val) :=
  monotone_nat_of_le_succ (fun t => (p.advancing t r).order hU)

theorem decreasing (hU : 6 ≤ U) (r : Room) :
    Antitone (fun t => (p.y t r).val) := by
  refine antitone_nat_of_succ_le fun t => ?_
  have h := (p.receding t r).order hU
  have h₁ := (p.y t r).isLt
  have h₂ := (p.y (t+1) r).isLt
  omega

/-- Both sides read the same rank at every enclosed observation. -/
theorem read (hU : 6 ≤ U) (hL : m ≤ 2^L) (r : Room) {t : ℕ}
    (ht : p.Middle t) :
    p.x t r = p.rank r ∧ p.y t r = p.rank r := by
  obtain ⟨_, hx, hy⟩ := lock (p.increasing hU r) (p.decreasing hU r)
    (fun s => (p.x s r).isLt.trans_le hL) (fun s => (p.y s r).isLt.trans_le hL)
    p.left_order p.right_order (fun j hj => (p.left_load r j hj).le)
    (fun j hj => (p.right_load r j hj).le) p.before ht.1 ht.2
  exact ⟨Fin.ext hx.symm, Fin.ext (hx.trans hy).symm⟩

end Pair

variable {v w : Fin 3 → Fin m → Fin q}

/-- At the two class changes the increasing and decreasing roles have
opposite event orders. Coordinate comparisons take place at two possibly
different times for each bit. Each of the two room loads is bounded
separately. -/
structure Trace (Room : Type*) (U L : ℕ) (v w : Fin 3 → Fin m → Fin q) where
  triple : Pair Room U m L
  coord : Fin 3 → Pair Room U m L
  switchX : ∀ (g : Fin 2) r, Change U
    (classCode q ((coord g.castSucc).x (coord g.castSucc).finish r).val)
    (classCode q ((coord g.succ).x 0 r).val)
  switchY : ∀ (g : Fin 2) r, Change U
    (1 - classCode q ((coord g.castSucc).y (coord g.castSucc).finish r).val)
    (1 - classCode q ((coord g.succ).y 0 r).val)
  forward : ∀ g r j, j < L → ∃ t s, triple.Middle t ∧ (coord g).Middle s ∧ Compare U
    (digit (v g (triple.x t r)).val (L-(j+1))) (digit (w g ((coord g).x s r)).val (L-(j+1)))
  backward : ∀ g r j, j < L → ∃ t s, triple.Middle t ∧ (coord g).Middle s ∧ Compare U
    (digit (w g ((coord g).x s r)).val (L-(j+1))) (digit (v g (triple.x t r)).val (L-(j+1)))

namespace Trace

variable (a : Trace Room U L v w)

theorem plus (hU : 6 ≤ U) (r : Room) :
    Monotone (fun g => classCode q ((a.coord g).rank r).val) := by
  refine Fin.monotone_iff_le_succ.mpr fun g => ?_
  have step := (a.switchX g r).order hU
  have first := (a.coord g.castSucc).increasing hU r (a.coord g.castSucc).ends
  have last := (a.coord g.succ).increasing hU r (Nat.zero_le (a.coord g.succ).anchor)
  exact ((monotone_classCode q first).trans step).trans (monotone_classCode q last)

theorem minus (hU : 6 ≤ U) (hL : m ≤ 2^L) (r : Room) :
    Antitone (fun g => classCode q ((a.coord g).rank r).val) := by
  refine Fin.antitone_iff_succ_le.mpr fun g => ?_
  have flip {i j : ℕ} (h : 1 - classCode q i ≤ 1 - classCode q j) :
      classCode q j ≤ classCode q i := by
    have bound (z : ℕ) : classCode q z ≤ 1 := by unfold classCode; split <;> omega
    have := bound i
    have := bound j
    omega
  have step := flip ((a.switchY g r).order hU)
  have first := (a.coord g.castSucc).decreasing hU r (a.coord g.castSucc).ends
  have last := (a.coord g.succ).decreasing hU r (Nat.zero_le (a.coord g.succ).anchor)
  have eqY (i : Fin 3) : (a.coord i).y (a.coord i).anchor r = (a.coord i).rank r :=
    ((a.coord i).read hU hL r ⟨le_rfl, (a.coord i).after⟩).2
  rw [← eqY, ← eqY]
  exact ((monotone_classCode q last).trans step).trans (monotone_classCode q first)

theorem vw (hU : 6 ≤ U) (hL : m ≤ 2^L) (g : Fin 3) (r : Room) (j : ℕ) (hj : j < L) :
    digit (v g (a.triple.rank r)).val (L-(j+1)) ≤
      digit (w g ((a.coord g).rank r)).val (L-(j+1)) := by
  obtain ⟨t,s,ht,hs,h⟩ := a.forward g r j hj
  rw [(a.triple.read hU hL r ht).1, ((a.coord g).read hU hL r hs).1] at h
  exact h.le

theorem wv (hU : 6 ≤ U) (hL : m ≤ 2^L) (g : Fin 3) (r : Room) (j : ℕ) (hj : j < L) :
    digit (w g ((a.coord g).rank r)).val (L-(j+1)) ≤
      digit (v g (a.triple.rank r)).val (L-(j+1)) := by
  obtain ⟨t,s,ht,hs,h⟩ := a.backward g r j hj
  rw [(a.triple.read hU hL r ht).1, ((a.coord g).read hU hL r hs).1] at h
  exact h.le

end Trace

/-- Slot counts and local occupancy bounds suffice. There is no assumption
that the occupants' ranks, classes or tested bits agree between tests. -/
theorem decode {R D k : ℕ} [Fintype Room] (b : Decode.Slots m R D U k Room)
    (a : Trace (↥b.regular) U L v w)
    (hL : 0 < L) (hk : k ≤ 64 * L) (hU : U = 210 * L) (hR : R ≤ 2 * D)
    (hq : q ≤ m) (hwidth : m ≤ 2 ^ L)
    (hw : ∀ g p, p.val < q → (w g p).val = p.val) :
    ∃ M : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑M) ∧ q ≤ M.card + 9 * D := by
  have h6 : 6 ≤ U := by omega
  exact b.decode (i := a.triple.rank) (s := fun g => (a.coord g).rank)
    hL hk hU hR hq hwidth a.triple.injective (fun g => (a.coord g).injective) hw
    (a.vw h6 hwidth) (a.wv h6 hwidth) (a.plus h6) (a.minus h6 hwidth)

/-- A full room at initialization contains four requests with balanced
adjustments. `p` and `n` count the requests of heights `U+1` and `U-1`. -/
theorem balanced {k p n : ℕ} (hU : 6 ≤ U) (hp : p ≤ k) (hn : n ≤ k)
    (h : k * U + p = 4 * U + n) : k = 4 ∧ p = n := by
  have he : k = 4 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hl | hg
    · have hsmall := Nat.mul_le_mul_right U (show k ≤ 3 by omega)
      omega
    · have hbig := Nat.mul_le_mul_right (U-1) (show 5 ≤ k by omega)
      rw [Nat.mul_sub k, Nat.mul_one] at hbig
      omega
  subst k
  exact ⟨rfl, by omega⟩

/-- At checkpoints one through four the counts by role are respectively
`(a,b,c,d)`, `(a,b,e,f)`, `(a,g,h,f)`, and `(a,i,j,f)`. Repeated variables
encode the requests that stay. The four equalities express only full
loads in the room. They force one request of each role at checkpoint four. -/
theorem initialization {a b c d e f g h i j : ℕ} (hU : 6 ≤ U)
    (h₁ : (a+b+c+d) * U + a = 4 * U + b)
    (h₂ : (a+b+e+f) * U + (a+e) = 4 * U + (b+f))
    (h₃ : (a+g+h+f) * U + a = 4 * U + f)
    (h₄ : (a+i+j+f) * U + (a+j) = 4 * U + (i+f)) :
    a = 1 ∧ i = 1 ∧ j = 1 ∧ f = 1 := by
  have hA := balanced hU (by omega) (by omega) h₁
  have hB := balanced hU (by omega) (by omega) h₂
  have hC := balanced hU (by omega) (by omega) h₃
  have hD := balanced hU (by omega) (by omega) h₄
  omega

end DSA.Hardness.Address
