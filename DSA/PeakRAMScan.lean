/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMInput

@[expose] public section

namespace DSA.RAM.Peak
open Exact

open Exact.Term Block
open scoped DSA.RAM.Block

variable {B n r : ℕ} {e : Events n} {h : Fin n → ℕ} {X : Instance (Fin n)}
    {m : Mem} {a : Header}

def advance := set (.lit 1) (reg 1 + positive - negative)
def promote := branch .less (reg 0) (reg 1) (set (.lit 0) (reg 1)) .skip
def stepLoad := advance ▷ promote
def measure := scan 7 nEvents stepLoad
def measureCost (n : ℕ) := 1+(2*n*(3+1+1)+1)

structure Current (e : Events n) (h : Fin n → ℕ) (r : ℕ) (m : Mem) : Prop where
  peak : m 0 = maximum e h r
  sum : m 1 = total e h r
  next : m 7 = r

theorem advance_step (u : e.Sorted X) (v : Room h a B) (hr : r < 2*n)
    (c : Current e h r m) :
    ∃ t, Runs B (data e h a) stepLoad m t 3 ∧ t 7 = r ∧ Current e h (r+1) (write t 7 (r+1)) := by
  have he := next u h hr
  have hp := positive_term (B := B) (e := e) (h := h) (a := a) c.next hr
  have hn := negative_term (B := B) (e := e) (h := h) (a := a) c.next hr
  have hg := ((((register c.sum).add hp).sub hn (by omega)).eq
    (by omega : _ = total e h (r+1))).assign 1 (v.load_bound _ _)
  let t := write m 1 (total e h (r+1))
  have hk : t 7 = r := by simp [t,write,c.next]
  have hx : t 0 = maximum e h r := by simp [t,write,c.peak]
  have hy : t 1 = total e h (r+1) := write_eq ..
  have hz := (register (B := B) (I := data e h a) hx).lt (register hy)
  unfold stepLoad promote
  by_cases hh : maximum e h r < total e h (r+1)
  · have hh' := hz.use (d := .skip) hh ((register hy).assign 0 (v.load_bound _ _))
    have hc := hg.seq hh'
    refine ⟨_,hc,?_,?_,?_,write_eq ..⟩ <;> simp [write,t,maximum,max_eq_right hh.le,c.next]
  have hh' := hz.miss (c := set (.lit 0) (reg 1)) hh
    ((Runs.skip _ _ _).weaken (by decide : 0 ≤ 1))
  have hc := hg.seq hh'
  exact ⟨_,hc,hk,by simp [write,hx,maximum,max_eq_left (le_of_not_gt hh)],
    by simp [write,hy],write_eq ..⟩

theorem measure_run (u : e.Sorted X) (v : Room h a B) :
    ∃ t, Runs B (data e h a) measure empty t (measureCost n) ∧ t 0 = maximum e h (2*n) := by
  have hi : Current e h 0 (write empty 7 0) := by
    constructor <;> simp [write,empty,start,maximum]
  have hb (r : ℕ) (_ : r ≤ 2*n) (t : Mem) (c : Current e h r t) :
      t 7 = r ∧ Term B (data e h a) t nEvents (2*n) := ⟨c.next,n_events⟩
  have hg (r : ℕ) (hr : r < 2*n) (t : Mem) (c : Current e h r t) := advance_step u v hr c
  obtain ⟨t,ht,hu⟩ := scanning _ hb v.count hg hi
  exact ⟨t,ht,hu.peak⟩

def emitPeak := pair (reg 0) (.lit 0) ▷ .atom (.emit (scratch 0))
def peakCode := measure ▷ emitPeak
def peakFuel (B n : ℕ) := timeBound peakCode ((measureCost n+1)*tick B)

theorem peak_run (u : e.Sorted X) (hi : X.Integral h) (v : Room h a B) :
    let s := runFor peakCode.program (encodeInput (data e h a)) (peakFuel B n)
    s.status = .halted ∧ s.time ≤ peakFuel B n ∧ result s = [↑⌈X.peak⌉₊] := by
  have hI := v.valid e
  obtain ⟨m,hm,ho⟩ := measure_run u v
  obtain ⟨s,hs,hs',hh,hv⟩ := hm hI (fun _ => Nat.zero_le _) {} (fun _ => rfl)
  obtain ⟨t,ht,ht',hr⟩ := prepare (a := reg 0) (b := .lit 0) hI hv hh
    trivial trivial (by decide) (by decide)
  have he := Exec.emit (encodeInput (data e h a)) t (scratch 0)
  rw [hr.left,show (reg 0).val _ m = maximum e h (2*n) from ho] at he
  have hf : Exec (encodeInput (data e h a)) peakCode {} (t.send (maximum e h (2*n)))
      ((measureCost n+1)*tick B) := by
    refine (hs.seq (ht.seq he)).weaken ?_
    have hl := hr.left_bits
    change bits (m 0) ≤ _ at hl
    rw [ho] at hl
    rw [add_mul,one_mul,tick,mul_assoc]
    have := tick_bound B
    omega
  obtain ⟨ha,hb,hc⟩ := executes hf
  refine ⟨ha,hc,?_⟩
  rw [peak_eq u hi,Nat.ceil_natCast]
  simpa [Frame.send,ht',hs',peakFuel] using hb

end DSA.RAM.Peak
