/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMInitParams
@[expose] public section

namespace DSA.RAM.Peak.Init
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

/-! Round the common box height once. Each iteration compares the next
geometric class with 1/q^18 using integer cross products. -/

set_option maxRecDepth 8192
variable {n d B j : ℕ} {I : Words} {m t : Mem}

def levels (d : ℕ) := Parameters.classes (Restore.degree d)
def proposalAt (d j : ℕ) := proposal (Restore.degree d) ((q d)^18) 1 j
def denom := reg 9 * reg 12
def numerator := reg 10 * (reg 12 + E.lit 1)
def candidate := ((reg 12 * numerator + denom) - E.lit 1) / denom
def renew := branch .lessEqual (E.lit 1 * reg 13 * reg 9) (reg 18 * reg 10)
  .skip (set (.lit 61) candidate)
def step := renew ▷ set (.lit 9) denom ▷ set (.lit 10) numerator
def round := set (.lit 9) (.lit 1) ▷ set (.lit 10) (.lit 1) ▷ set (.lit 61) (reg 12) ▷
  scan 8 (reg 14) step
def roundCost (d : ℕ) := 1+(1+(1+(1+(levels d*(4+1+1)+1))))

structure GridState (d j : ℕ) (m : Mem) : Prop where
  p : Params d m
  den : m 9 = (Restore.degree d)^j
  num : m 10 = (Restore.degree d+1)^j
  index : m 8 = j
  height : m 61 = proposalAt d j

theorem candidateTerm (u : GridState d j m) (hd : 0 < d) :
    Term B I m candidate (value (Restore.degree d) (j+1)) := by
  have r := register (B := B) (I := I) u.p.degree
  have hn := ((register u.num).mul (r.add (lit 1))).eq (pow_succ _ _).symm
  have ht := ((register u.den).mul r).eq (pow_succ _ _).symm
  have hp : 0 < (Restore.degree d)^(j+1) := Nat.pow_pos (D_pos (Restore.large hd))
  exact ((((r.mul hn).add ht).sub (lit 1) (by omega)).div ht hp)

theorem renew_run (I : Words) (h : Space n d B) (hd : 0 < d) (hj : j < levels d)
    (u : GridState d j m) :
    ∃ t, Runs B I renew m t 2 ∧ t 61 = proposalAt d (j+1) ∧ ∀ i, i ≠ 61 → t i = m i := by
  have hc := (((lit (B := B) (I := I) 1).mul (register u.p.tiny)).mul
    (register u.den)).le ((register u.p.den).mul (register u.num))
  unfold renew
  rw [proposalAt,proposal_succ (Restore.large hd) (Nat.pow_pos (positive hd))]
  split
  · rename_i he
    have hu := hc.use (d := set (.lit 61) candidate) he ((Runs.skip _ _ _).weaken (by decide : 0 ≤ 1))
    exact ⟨m,hu,u.height,fun _ _ => rfl⟩
  rename_i he
  have hb := (value_le (Restore.large hd) (j+1)).trans
    ((Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_le_succ hj)).trans (h.powers hd))
  have hw := hc.miss (c := .skip) he ((candidateTerm u hd).assign 61 hb)
  exact ⟨_,hw,write_eq ..,fun _ hi => write_ne hi _ _⟩

def Change (m t : Mem) := ∀ i, i ≠ 8 → i ≠ 9 → i ≠ 10 → i ≠ 61 → t i = m i

theorem step_run (I : Words) (h : Space n d B) (hd : 0 < d) (hj : j < levels d)
    (u : GridState d j m) :
    ∃ t, Runs B I step m t 4 ∧ t 8 = j ∧ GridState d (j+1) (write t 8 (j+1)) ∧ Change m t := by
  obtain ⟨v,hv,he,hf⟩ := renew_run I h hd hj u
  have p : Params d v := u.p.keep fun i _ _ => hf _ (by omega)
  have hn := (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ_of_le hj)).trans (h.powers hd)
  have hd' := (Nat.pow_le_pow_left (Nat.le_succ _) _).trans hn
  have ha := (((register (I := I) ((hf _ (by decide)).trans u.den)).mul
    (register p.degree)).eq (pow_succ _ _).symm).assign 9 hd'
  let w := write v 9 (Restore.degree d^(j+1))
  have hw : w 10 = (Restore.degree d+1)^j :=
    (write_ne (by decide) _ _).trans ((hf _ (by decide)).trans u.num)
  have hb := (((register (I := I) hw).mul ((register (p.update 9 _).degree).add
    (lit 1))).eq (pow_succ _ _).symm).assign 10 hn
  unfold step
  have hs := hv.seq (ha.seq hb)
  refine ⟨_,hs,?_,⟨(((p.update 9 _).update 10 _).update 8 _),?_,?_,write_eq ..,?_⟩,?_⟩
  · simp [w,write,hf,u.index]
  · simp [w,write]
  · simp [write]
  · simp [w,write,he]
  intro i hi h9 h10 h61
  unfold w
  rw [write_ne h10,write_ne h9,hf i h61]

theorem round_run (I : Words) (h : Space n d B) (hd : 0 < d) (p : Params d m) :
    ∃ t, Runs B I round m t (roundCost d) ∧ Params d t ∧ t 61 = Nominal.boxHeight d ∧
      Change m t := by
  let R (j : ℕ) (t : Mem) := GridState d j t ∧ Change m t
  have hp := h.degree hd
  have ha := (lit (I := I) (m := m) 1).assign 9 (show 1 ≤ B by omega)
  have hb := (lit (I := I) (m := write m 9 1) 1).assign 10 (show 1 ≤ B by omega)
  have pc := (p.update 9 1).update 10 1
  have hc := (register (I := I) pc.degree).assign 61 (by omega : Restore.degree d ≤ B)
  have init : R 0 (write (write (write (write m 9 1) 10 1) 61 (Restore.degree d)) 8 0) := by
    refine ⟨⟨(pc.update 61 _).update 8 _,?_,?_,write_eq ..,?_⟩,?_⟩
    · simp [write]
    · simp [write]
    · simp [write,proposalAt,proposal_zero]
    intro i hi h9 h10 h61
    rw [write_ne hi,write_ne h61,write_ne h10,write_ne h9]
  have work (j : ℕ) (hj : j < levels d) (v : Mem) (hv : R j v) :
      ∃ t, Runs B I step v t 4 ∧ t 8 = j ∧ R (j+1) (write t 8 (j+1)) := by
    obtain ⟨t,ht,he,hu,hf⟩ := step_run I h hd hj hv.1
    refine ⟨_,ht,he,hu,?_⟩
    intro i hi h9 h10 h61
    rw [write_ne hi,hf i hi h9 h10 h61,hv.2 i hi h9 h10 h61]
  obtain ⟨t,ht,u,f⟩ := scanning (b := reg 14) R
    (fun _ _ _ a => ⟨a.1.index,register a.1.p.levels⟩) (h.levels hd) work init
  refine ⟨_,ha.seq (hb.seq (hc.seq ht)),u.p,?_,f⟩
  rw [u.height,proposalAt,proposal_eq (Restore.large hd),Nominal.boxHeight]
  change Reduction.integerHeight _ (↑(1:ℕ) / ↑((q d)^18)) =
    Reduction.integerHeight _ ((1/(↑(q d):ℚ))^18)
  rw [Nat.cast_one,Nat.cast_pow,div_pow,one_pow]

end DSA.RAM.Peak.Init
