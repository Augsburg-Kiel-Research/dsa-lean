/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMRounding

@[expose] public section

namespace DSA.RAM.Peak
open Exact

open Exact.Term DSA.Parameters
open scoped DSA.RAM.Block

variable {B n D P j : ℕ} {e : Events n} {h : Fin n → ℕ}
    {m t : Mem} {i : Fin n}

structure Limits (D B : ℕ) (h : Fin n → ℕ) : Prop where
  room : Room h (header D) B
  large : 1024 ≤ D
  powers : (D+1)^(classes D+1) ≤ B
  jobs : 2*n+1 ≤ B

theorem Limits.one (u : Limits D B h) : 1 ≤ B := (D_pos u.large).trans_le u.room.degree

theorem Limits.pow (u : Limits D B h) (hj : j ≤ classes D) :
    (D+1)^j ≤ B := (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ_of_le hj)).trans u.powers

theorem Limits.pow' (u : Limits D B h) (hj : j ≤ classes D) :
    D^j ≤ B := (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (u.pow hj)

structure Job (P : ℕ) (i : Fin n) (m : Mem) : Prop where
  peak : m 0 = P
  index : m 7 = i.val

theorem Job.stable (c : Job P i m) {l : ℕ} (u : Keep l m t) (h : 8 ≤ l := by decide) :
    Job P i t :=
  ⟨(u.before 0 (by omega)).trans c.peak,(u.before 7 (by omega)).trans c.index⟩

structure Powers (D j : ℕ) (m : Mem) : Prop where
  den : m 9 = D^j
  num : m 10 = (D+1)^j

abbrev source (e : Events n) (h : Fin n → ℕ) (D : ℕ) := data e h (header D)

def nextDen := reg 9 * degree
def nextNum := reg 10 * (degree + E.lit 1)
def nextValue := ((degree * nextNum + nextDen) - E.lit 1) / nextDen

theorem Powers.den_term (c : Powers D j m) :
    Term B (source e h D) m nextDen (D^(j+1)) :=
  ((register c.den).mul degree_term).eq (pow_succ D j).symm

theorem Powers.num_term (c : Powers D j m) :
    Term B (source e h D) m nextNum ((D+1)^(j+1)) :=
  ((register c.num).mul (degree_term.add (lit 1))).eq (pow_succ (D+1) j).symm

theorem Powers.value_term (c : Powers D j m) (hd : 1024 ≤ D) :
    Term B (source e h D) m nextValue (value D (j+1)) := by
  have hn := c.num_term (B := B) (e := e) (h := h)
  have ht := c.den_term (B := B) (e := e) (h := h)
  have hp : 0 < D^(j+1) := Nat.pow_pos (D_pos hd)
  exact ((((degree_term.mul hn).add ht).sub (lit 1) (by omega)).div ht hp)

def refresh := branch .lessEqual (height * threshold * reg 9) (reg 0 * reg 10)
  .skip (set (.lit 11) nextValue)
def increase := set (.lit 9) nextDen ▷ set (.lit 10) nextNum
def level := refresh ▷ increase

theorem refresh_run (u : Limits D B h) (hp : 0 < P) (c : Job P i m) (p : Powers D j m)
    (hj : j < classes D) (hx : m 11 = proposal D P (h i) j) :
    ∃ t, Runs B (source e h D) refresh m t 2 ∧ Keep 11 m t ∧
      t 11 = proposal D P (h i) (j+1) := by
  have hh : Term B (source e h D) m height (h i) := height_term c.index i.isLt
  have ha := (hh.mul threshold_term).mul (register p.den)
  have hb := (register (B := B) (I := source e h D) c.peak).mul (register p.num)
  have hg := ha.le hb
  unfold refresh
  rw [proposal_succ u.large hp]
  split
  · rename_i hle
    have hu := hg.use (d := set (.lit 11) nextValue) hle ((Runs.skip _ _ _).weaken
      (by decide : 0 ≤ 1))
    exact ⟨_,hu,Keep.refl ..,hx⟩
  rename_i hgt
  have hv := (value_le u.large (j+1)).trans
    ((Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_le_succ hj)).trans u.powers)
  have hu := hg.miss (c := .skip) hgt ((p.value_term u.large).assign 11 hv)
  exact ⟨_,hu,Keep.write _ 11 _,write_eq ..⟩

theorem increase_run (u : Limits D B h) (hj : j < classes D) (p : Powers D j m) :
    ∃ t, Runs B (source e h D) increase m t 2 ∧ Keep 9 m t ∧
      Powers D (j+1) t ∧ t 11 = m 11 := by
  have hd := (p.den_term (e := e) (h := h)).assign 9 (u.pow' hj)
  have hx : write m 9 (D^(j+1)) 10 = (D+1)^j := by simp [write,p.num]
  have hn : Term B (source e h D) (write m 9 (D^(j+1))) nextNum ((D+1)^(j+1)) :=
    ((register hx).mul (degree_term.add (lit 1))).eq (pow_succ (D+1) j).symm
  have hh := hd.seq (hn.assign 10 (u.pow hj))
  exact ⟨_,hh,(Keep.write (l := 9) m 9 _).update _ _,
    ⟨by simp [write],write_eq ..⟩,by simp [write]⟩

end DSA.RAM.Peak
