/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinTrailTape

@[expose] public section

namespace DSA.Join.BatchPair.SplitCode.Bisect
open Batch Machine Copies

/-! The bisection routine is parameterized by a point query. The two
endpoints are cached. Every update uses a single additional query. -/

abbrev Probe := ℕ × ℚ
abbrev Window := Probe × Probe

def midpoint (w : Window) := (w.1.1 + w.2.1) / 2

def choose (w : Window) (m : Probe) : Window :=
  if w.1.1 < m.1 ∧ (m.1-w.1.1:ℕ)*(w.2.2-w.1.2) ≤ (w.2.1-w.1.1:ℕ)*(m.2-w.1.2) then
    (w.1,m)
  else (m,w.2)

def test (f : ℕ → ℚ) (j : ℕ) : Probe := (j,f j)

def advance (f : ℕ → ℚ) (w : Window) (_ : ℕ) :=
  choose w (test f (midpoint w))

def start (f : ℕ → ℚ) (n : ℕ) := (test f 0,test f n)
def rounds (n : ℕ) := List.range (Nat.clog 2 n)
def search (f : ℕ → ℚ) (n : ℕ) := (rounds n).foldl (advance f) (start f n)

variable {n : ℕ} {f : ℕ → ℚ} {w : Window} {δ : ℚ}

structure Kept (f : ℕ → ℚ) (n : ℕ) (w : Window) : Prop where
  le : w.1.1 ≤ w.2.1
  bound : w.2.1 ≤ n
  left : w.1.2 = f w.1.1
  right : w.2.2 = f w.2.1

theorem Kept.start (f : ℕ → ℚ) (n : ℕ) : Kept f n (Bisect.start f n) :=
  ⟨Nat.zero_le _,le_rfl,rfl,rfl⟩

theorem Kept.step (h : Kept f n w) (i : ℕ) : Kept f n (advance f w i) := by
  obtain ⟨hle,hn,hl,hr⟩ := h
  have hh : w.1.1 ≤ midpoint w ∧ midpoint w ≤ w.2.1 := by unfold midpoint;omega
  unfold advance choose
  split
  · exact ⟨hh.1,hh.2.trans hn,hl,rfl⟩
  · exact ⟨hh.2,hn,rfl,hr⟩

def Above (w : Window) (δ : ℚ) :=
  δ * (w.2.1-w.1.1:ℕ) < w.2.2-w.1.2

theorem Above.lt (hh : Above w δ) (h : Kept f n w) : w.1.1 < w.2.1 := by
  refine h.le.lt_of_ne ?_
  intro he
  simp [Above,h.left,h.right,he] at hh

theorem Above.next (hh : Above w δ) (h : Kept f n w) (i : ℕ) :
    Above (advance f w i) δ := by
  have hl := hh.lt h
  have hm : w.1.1 ≤ midpoint w ∧ midpoint w < w.2.1 := by unfold midpoint;omega
  have ht : (↑(midpoint w-w.1.1:ℕ):ℚ)+(↑(w.2.1-midpoint w:ℕ):ℚ) =
      ↑(w.2.1-w.1.1:ℕ) := by
    rw [← Nat.cast_add]
    congr 1;omega
  have hp : (0:ℚ) < ↑(w.2.1-w.1.1:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hl
  have hr : (0:ℚ) < ↑(w.2.1-midpoint w:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hm.2
  unfold Above at *
  by_cases hc : w.1.1 < midpoint w ∧ (midpoint w-w.1.1:ℕ)*(w.2.2-w.1.2) ≤ (w.2.1-w.1.1:ℕ)*(f (midpoint w)-w.1.2)
  · have he : advance f w i = (w.1,test f (midpoint w)) := ite_eq_left hc
    rw [he]
    simp only [test]
    have hz : (0:ℚ) < ↑(midpoint w-w.1.1:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hc.1
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith [hc.2,mul_lt_mul_of_pos_left hh hz]
  · have he : advance f w i = (test f (midpoint w),w.2) := ite_eq_right hc
    rw [he]
    simp only [test]
    rcases hm.1.eq_or_lt with he|he
    · simp [← he,h.left] at hh ⊢
      exact hh
    · have hlt := lt_of_not_ge (fun h => hc ⟨he,h⟩)
      apply lt_of_mul_lt_mul_left _ hp.le
      linarith [mul_lt_mul_of_pos_left hh hr,congrArg (fun x => x*(w.2.2-w.1.2)) ht]

theorem narrow (hh : Above w δ) (h : Kept f n w) {k : ℕ}
    (hk : w.2.1-w.1.1 ≤ 2^(k+1)) (i : ℕ) :
    (advance f w i).2.1-(advance f w i).1.1 ≤ 2^k := by
  have := hh.lt h
  rw [pow_succ] at hk
  unfold advance choose
  split <;> simp only [test,midpoint] <;> omega

theorem bisect (hh : Above w δ) (h : Kept f n w) (xs : List ℕ)
    (hk : w.2.1-w.1.1 ≤ 2^xs.length) :
    let v := xs.foldl (advance f) w
    Kept f n v ∧ v.2.1 = v.1.1+1 ∧ δ < v.2.2-v.1.2 := by
  induction xs generalizing w with
  | nil =>
    have := hh.lt h
    simp only [List.length_nil,pow_zero] at hk
    have he : w.2.1 = w.1.1+1 := by omega
    exact ⟨h,he,by simpa [Above,he] using hh⟩
  | cons i xs ih =>
    exact ih (hh.next h i) (h.step i) (narrow hh h hk i)

theorem succeeds (hh : δ * (n:ℚ) < f n - f 0) :
    let v := search f n
    Kept f n v ∧ v.2.1 = v.1.1+1 ∧ δ < v.2.2-v.1.2 :=
  bisect (δ := δ) (by simpa [Above,start,test] using hh) (Kept.start f n) (rounds n)
    (by simpa [start,test,rounds] using Nat.le_pow_clog (by decide : 1 < 2) n)

end DSA.Join.BatchPair.SplitCode.Bisect
