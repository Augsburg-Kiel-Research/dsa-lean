/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMRun

@[expose] public section

namespace DSA.RAM.Peak
open Exact

open Block

variable {B n D H : ℕ} {h : Fin n → ℕ}

def allowance (n H D : ℕ) := n+n+1+H+n*H+2^(D^6)
def heightBits (n H D : ℕ) := n.size + H.size + D^6 + 1

theorem limits (hd : 1024 ≤ D) (hh : ∀ i, h i ≤ H) : Limits D (allowance n H D) h := by
  have hp := D_pos hd
  have hc := Parameters.classes_le hd
  have hb : D^5 ≤ D^6 := Nat.pow_le_pow_right hp (by decide)
  have ht : D^6 ≤ 2^(D^6) := Nat.lt_two_pow_self.le
  have ht' : D ≤ D^6 := Nat.le_self_pow (by decide) _
  have hx : (D+1)^(Parameters.classes D + 1) ≤ 2^(D^6) := by
    refine le_trans (Nat.pow_le_pow_left (show D+1 ≤ 2^D from Nat.lt_two_pow_self) _) ?_
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    exact (Nat.mul_le_mul_left D (by omega : Parameters.classes D + 1 ≤ D^5)).trans_eq
      (pow_succ' D 5).symm
  have hg : (header D).tiny ≤ 2^(D^6) := by
    have hu : Parameters.bits D ≤ Parameters.classes D := Nat.le_mul_of_pos_left _ hp
    exact (Parameters.tiny_le hd).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hs : ∑ i, h i ≤ n*H := by
    simpa using Finset.sum_le_card_nsmul Finset.univ h H (fun i _ => hh i)
  unfold allowance
  refine ⟨⟨by omega,fun i => (hh i).trans (by omega),by omega,?_,by omega,?_⟩,
    hd,by omega,by omega⟩
  · change D ≤ _;omega
  · change Parameters.classes D ≤ _;omega

theorem span_le (n H D : ℕ) :
    Exact.span (allowance n H D) ≤ 16 * heightBits n H D := by
  have hs (a b : ℕ) : (a+b).size ≤ a.size + b.size + 1 := by
    have := Exact.sum a b
    rw [nat_bits,nat_bits,nat_bits] at this
    omega
  have ha := hs (n+n+1+H+n*H) (2^(D^6))
  rw [Nat.size_pow] at ha
  have hb := hs (n+n+1+H) (n*H)
  have hc := hs (n+n+1) H
  have hd := hs (n+n) 1
  rw [Nat.size_one] at hd
  have he := hs n n
  have hf := Exact.product n H
  rw [nat_bits,nat_bits,nat_bits] at hf
  unfold Exact.span allowance heightBits
  omega

theorem unit_le (hd : 1024 ≤ D) : units D n ≤ 72*(n+1)*D^5 := by
  have h := Parameters.classes_le hd
  have h' := Nat.mul_le_mul_left n h
  have h'' : 1 ≤ D^5 := Nat.pow_pos (D_pos hd)
  have h₃ := Nat.mul_le_mul_left n h''
  unfold units measureCost convertCost screenCost roundingCost printCost
  linarith

def fixed := 72*(8*limit)*16^3*penalty computation.program+1
def time (n H D : ℕ) := fixed*(n+1)*D^5*(heightBits n H D)^3

theorem fuel_aux (p : ℕ) (hd : 1024 ≤ D) :
    units D n*tick (allowance n H D)*p+1 ≤
      (72*(8*limit)*16^3*p+1)*(n+1)*D^5*(heightBits n H D)^3 := by
  have hc := Nat.mul_le_mul_right p (Nat.mul_le_mul (unit_le (n := n) hd)
    (Nat.mul_le_mul_left (8*limit) (Nat.pow_le_pow_left (span_le n H D) 3)))
  rw [add_mul _ 1,add_mul,add_mul,one_mul]
  apply Nat.add_le_add
  · apply hc.trans_eq
    ring
  · exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (D_pos hd)))
      (Nat.pow_pos (Nat.succ_pos _))

theorem fuel_le (hd : 1024 ≤ D) : fuel D n (allowance n H D) ≤ time n H D :=
  fuel_aux (penalty computation.program) hd

variable {e : Events n} {X : Instance (Fin n)} [Nonempty (Fin n)]

def Correct (e : Events n) (h : Fin n → ℕ) (X : Instance (Fin n)) (D t : ℕ) :=
  let s := runFor program (input e h D) t
  s.status = .halted ∧ s.time ≤ t ∧ result s = response D X h ∧
  ∀ i ≤ t, footprint (runFor program (input e h D) i) ≤ t

theorem uniform (u : e.Sorted X) (hi : X.Integral h)
    (hd : 1024 ≤ D) (hh : ∀ i, h i ≤ H) {t : ℕ} (ht : time n H D ≤ t) :
    Correct e h X D t := by
  obtain ⟨hs,hc,he⟩ := solved u hi (limits hd hh)
  have hf := (fuel_le hd).trans ht
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hf
  have ha : runFor program (input e h D) t =
      runFor program (input e h D) (fuel D n (allowance n H D)) := by
    rw [hz,runFor,run_add]
    exact run_absorbed _ _ (by change (runFor program _ _).status ≠ _;simp [hs]) _
  unfold Correct
  dsimp only
  rw [ha]
  refine ⟨hs,hc.trans hf,he,?_⟩
  intro i h
  exact (prefix_space _ _ h).trans (by rw [ha];exact hc.trans hf)

end DSA.RAM.Peak
