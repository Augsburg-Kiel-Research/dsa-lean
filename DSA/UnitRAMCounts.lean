/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.UnitRAMExecute
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Aggregate sizes of the unit-boxing scans

The counts below refer to list lengths and Cartesian products. A
guarded inner scan contributes at most the size of its full product.
For instance, determining which old labels meet a request uses at
most one test per old-label/request pair. This accounting is separate
from the machine's bit cost for one such test.
-/
namespace DSA.Box.Fast
open Finset Algorithm
variable {ι : Type} {X : Instance ι} {b s m n d R : ℕ} {u : ℚ} {ms : List ℚ}
    {xs ys zs : List ι}

def side (R M : ℕ) := M + capacity R + 4*R + 3

def Visit.scans (v : Visit) :=
  v.jobs * (2*(v.old+1) + (v.marks+1)^2 +
    (v.residual+1)*(v.old+v.residual+1))

theorem Visit.scans_bound {v : Visit} {M : ℕ} (h : Visit.Good R M v) :
    v.scans ≤ v.jobs * (4*side R M^2) := by
  obtain ⟨_,ho,hm,hr,_⟩ := h
  let k := side R M
  have ha : v.old+1 ≤ k := by unfold k side;omega
  have hb : v.marks+1 ≤ k := by unfold k side;omega
  have hc : v.residual+1 ≤ k := by unfold k side;omega
  have hd : v.old+v.residual+1 ≤ k := by unfold k side;omega
  have he : k ≤ k^2 := by rw [pow_two];exact Nat.le_mul_of_pos_right _ (by omega)
  have hf := Nat.pow_le_pow_left hb 2
  have hg := Nat.mul_le_mul hc hd
  rw [← pow_two] at hg
  apply Nat.mul_le_mul_left
  change _ ≤ 4*k^2
  omega

theorem scans_bound {vs : List Visit} {M : ℕ} (h : ∀ v ∈ vs, Visit.Good R M v) :
    (vs.map Visit.scans).sum ≤ mass vs * (4*side R M^2) := by
  induction vs with
  | nil => simp [mass]
  | cons v vs ih =>
    rw [List.map_cons,List.sum_cons,show mass (v::vs) = v.jobs + mass vs from rfl,add_mul]
    exact Nat.add_le_add (Visit.scans_bound (h v List.mem_cons_self))
      (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem calls_bound {vs : List Visit} {M : ℕ} (h : ∀ v ∈ vs, Visit.Good R M v) :
    vs.length ≤ mass vs := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.length_cons,show mass (v::vs) = v.jobs + mass vs from rfl,add_comm]
    exact Nat.add_le_add (h v List.mem_cons_self).1
      (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem side_le (hm : 0 < m) (d : ℕ) :
    side (budget m) (d*capacity (budget m)) ≤ 2500 * m^4 * (d+1) := by
  have ha := capacity_bound hm
  have hb := Nat.mul_le_mul_left d ha
  have hh : budget m ≤ 24*m^2 := by simpa [pow_two,Nat.mul_assoc] using budget_le hm
  have ht : 1 ≤ m^4 := Nat.pow_pos hm
  have he : m^2 ≤ m^4 := Nat.pow_le_pow_right hm (by decide)
  unfold side
  linarith [Nat.zero_le (d*m^4)]

def volume (b s n : ℕ) (vs : List Visit) :=
  (vs.map Visit.scans).sum + n*rowCount b s n + n*(n.size+1)

theorem volume_bound {vs : List Visit} (hb : 0 < b) (hs : 0 < s)
    (h : ∀ v ∈ vs, Visit.Good (budget (b*s*s)) (width b s n) v)
    (hw : mass vs ≤ n.size*n) :
    volume b s n vs ≤ 37500000 * b^8 * s^16 * n * (n.size+1)^3 := by
  let k := side (budget (b*s*s)) (width b s n)
  have hk : 1 ≤ k := by unfold k side;omega
  have hr : rowCount b s n ≤ k := by unfold rowCount k side;omega
  have ha := (scans_bound h).trans (Nat.mul_le_mul_right _ hw)
  have h₁ : k ≤ k^2 := by rw [pow_two];exact Nat.le_mul_of_pos_right _ hk
  have h₂ : n*rowCount b s n ≤ n*k^2 := Nat.mul_le_mul_left _ (hr.trans h₁)
  have h₃ : n*(n.size+1) ≤ n*(n.size+1)*k^2 := Nat.le_mul_of_pos_right _ (by omega)
  have h₄ : n*k^2 ≤ n*(n.size+1)*k^2 :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have he : k ≤ 2500*(b*s*s)^4*(n.size+1) := side_le (Nat.mul_pos (Nat.mul_pos hb hs) hs) _
  calc
    volume b s n vs ≤ 6*n*(n.size+1)*k^2 := by
      change _ ≤ _*(4*k^2) at ha
      unfold volume
      linarith [Nat.zero_le (n*k^2)]
    _ ≤ 6*n*(n.size+1)*(2500*(b*s*s)^4*(n.size+1))^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)
    _ = _ := by ring

variable [DecidableEq ι]

theorem counts (X : Instance ι) (hb : 0 < b) (hs : 0 < s) (hd : xs.Nodup) :
    let n := xs.length
    let vs := (plan X b s xs).visits
    vs.length ≤ n.size*n ∧ mass vs ≤ n.size*n ∧
      volume b s n vs ≤ 37500000 * b^8 * s^16 * n * (n.size+1)^3 := by
  have hp := (locate_spec X hb hs hd).2.2
  exact ⟨(calls_bound hp.good).trans hp.work,hp.work,volume_bound hb hs hp.good hp.work⟩

end DSA.Box.Fast
