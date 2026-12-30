/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMRestoreBounds
public import DSA.GroupLoaded
@[expose] public section

namespace DSA.RAM.Peak.Init
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

/-! A common word bound for loading, geometry, and output assembly.
The precision-dependent summand in the bit length does not multiply the input size. -/

variable {n d B M : ℕ}

def q (d : ℕ) := Restore.reciprocal (Restore.degree d)
def rows (d : ℕ) := 2*(q d)^18
def unit (n : ℕ) := 2^depthBound (2*n)
def horizon (n : ℕ) := unit n*(2*n+1)
def budget (n d : ℕ) := (Restore.radius n (Restore.degree d))^24

theorem span_bound (n d : ℕ) :
    Exact.span (budget n d) ≤ 24*(n.size+(32768*d)^6+7)+3 := by
  unfold budget Restore.radius Exact.span Restore.degree
  rw [← pow_mul,Nat.size_pow,precision_eq]
  unfold precision
  omega

theorem positive (hd : 0 < d) : 0 < q d := Restore.reciprocal_pos (Restore.large hd)

theorem unit_pos (n : ℕ) : 0 < unit n := Nat.pow_pos (by decide)
theorem unit_le (n : ℕ) : unit n ≤ horizon n :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

structure Space (n d B : ℕ) : Prop where
  jobs : 2*n+1 ≤ B
  count : rows d+1 ≤ B
  power : 2^((Restore.degree d)^6) ≤ B
  integer : Reduction.integerBound (Restore.degree d) ≤ B
  horizon : Init.horizon n ≤ B
  stack : afterTmp n (rows d) + (depthBound (2*n)+1)*basePtr n (rows d) ≤ B
  aux : (rows d+1)*(Init.horizon n+1) ≤ B
  cells : ∀ s ≤ scale (64*n^2*d) (q d), Cohort.U n s (Init.horizon n) ≤ B ∧ s*(1+n) ≤ B ∧
    basePtr n (rows d) + s + n + q d + Init.horizon n + 2 ≤ B

theorem plus {i x y : ℕ} (hm : 2 ≤ M) (hx : x ≤ M^i) (hy : y ≤ M^i) :
    x+y ≤ M^(i+1) := by
  rw [pow_succ']
  apply le_trans _ (Nat.mul_le_mul_right _ hm)
  omega

theorem space (hd : 0 < d) (hb : budget n d ≤ B) : Space n d B := by
  let D := Restore.degree d
  let M := Restore.radius n D
  have b := Restore.bounds n hd
  have hm : 1024 ≤ M := (Restore.large hd).trans b.degree
  have he : 2^(D^6) ≤ M := Nat.pow_le_pow_right (by decide) (by omega)
  have hn : 2*n+1 < M := by
    have hc : 2*2^n.size ≤ M := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.lt_size_self n
    omega
  have ht : (2*n+1).size ≤ n.size+D^6+7 := Nat.size_le.mpr hn
  have hw : unit n ≤ M^2 := by
    unfold unit depthBound M Restore.radius
    rw [← pow_mul,mul_comm _ 2]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hh : horizon n ≤ M^3 :=
    (Nat.mul_le_mul hw hn.le).trans_eq (pow_succ M 2).symm
  have hr : rows d ≤ M^2 := by
    rw [rows,sq]
    exact Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_right (positive hd)
      (by decide : 18 ≤ 40)).trans b.power)
  have step (i : ℕ) : 1024*M^i ≤ M^(i+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ hm
  have up {i j : ℕ} (h : i ≤ j) : M^i ≤ M^j :=
    Nat.pow_le_pow_right (by omega) h
  have down {i : ℕ} (h : 0 < i) : M ≤ M^i := Nat.le_self_pow h.ne' _
  have ok {i : ℕ} (h : i ≤ 24) : M^i ≤ B := (up h).trans hb
  have hB := (down (by decide : 0 < 24)).trans hb
  have hr' : rows d+1 ≤ M^3 := by have := down (by decide : 0 < 2);have : 1024*M^2 ≤ M^3 := step 2;omega
  have hh' : horizon n+1 ≤ M^4 := by have := down (by decide : 0 < 3);have : 1024*M^3 ≤ M^4 := step 3;omega
  refine ⟨hn.le.trans hB,hr'.trans (ok (by decide)),he.trans hB,b.integer.trans
    (ok (by decide)),hh.trans (ok (by decide)),?_,?_,?_⟩
  · have hc : afterTmp n (rows d) ≤ M^3 := by
      unfold afterTmp basePtr loc slots
      have : 1024*M^2 ≤ M^3 := step 2
      have := down (by decide : 0 < 2)
      omega
    have ha : basePtr n (rows d) ≤ M^3 := (Nat.le_add_right ..).trans hc
    have hu : depthBound (2*n)+1 ≤ M^2 := by
      have hv : (2*n+1).size ≤ 2*n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
      have : 1024*M^1 ≤ M^2 := step 1
      rw [pow_one] at this
      unfold depthBound
      omega
    have hx := Nat.mul_le_mul hu ha
    rw [← pow_add] at hx
    exact (plus (by omega) (hc.trans (up (by decide : 3 ≤ 2+3))) hx).trans (ok (by decide))
  · have hx := Nat.mul_le_mul hr' hh'
    rw [← pow_add] at hx
    exact hx.trans (ok (by decide))
  intro s hs
  have hs' : s ≤ M^6 := by
    apply hs.trans
    apply (Nat.mul_le_mul (Nat.mul_le_mul (show 4 ≤ M by omega) b.heights)
      ((Nat.pow_le_pow_right (positive hd) (by decide : 18 ≤ 40)).trans b.power)).trans_eq
    change M*M^4*M = M^6
    ring
  have hs1 : s+1 ≤ M^7 := by have := down (by decide : 0 < 6);have : 1024*M^6 ≤ M^7 := step 6;omega
  have hn' : 1+n ≤ M := by omega
  have ah : (horizon n+1)*n ≤ M^5 :=
    (Nat.mul_le_mul hh' b.jobs).trans_eq (pow_succ M 4).symm
  have as : (s+1)*(s+1) ≤ M^14 := (Nat.mul_le_mul hs1 hs1).trans_eq (pow_add M 7 7).symm
  constructor
  · unfold Cohort.U
    apply le_trans _ (ok (by decide : 15 ≤ 24))
    have h₁ : 1024*M^14 ≤ M^15 := step 14
    have h₂ := up (by decide : 5 ≤ 14)
    have h₃ := up (by decide : 7 ≤ 14)
    have h₄ := down (by decide : 0 < 14)
    omega
  refine ⟨?_,?_⟩
  · exact ((Nat.mul_le_mul hs' hn').trans_eq (pow_succ M 6).symm).trans (ok (by decide))

  apply le_trans _ (ok (by decide : 8 ≤ 24))
  have h₁ : 1024*M^7 ≤ M^8 := step 7
  have h₂ := up (by decide : 3 ≤ 7)
  have h₃ := up (by decide : 2 ≤ 7)
  have h₄ := down (by decide : 0 < 7)
  have h₅ : q d ≤ M := b.reciprocal
  unfold basePtr loc slots
  omega

end DSA.RAM.Peak.Init
