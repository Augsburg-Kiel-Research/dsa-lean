/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMPipelineIndex
@[expose] public section

namespace DSA.RAM.Peak.Pipeline.Bank
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

/-! Each bank is immutable after its producer halts. A port consists of a
fixed offset instruction sequence and a scan. The destination receives
the emitted words in order. Even the full-bank transfer uses this code. -/

variable {T x k : ℕ} {I : Input} {s : Frame 8} {c : Index} {b : Bool}

def clip : Block 8 := .cond ⟨.less,3,6⟩ (.atom (.intMove 6 3)) .skip

theorem clip_spec (h : At I x s) (ht : I.size ≤ T) (hx : bits x ≤ Q T) :
    ∃ t, Exec I clip s t (4*Q T+3) ∧ At I (min x I.size) t := by
  have hh := small (show I.size ≤ T+1 by omega)
  by_cases he : I.size < x
  · have hg : Test.eval (k:=8) ⟨.less,3,6⟩ s = true := by
      simp [Test.eval,h.top,h.pivot,compareInt,he]
    rw [min_eq_right he.le]
    refine ⟨_,(Exec.yes hg (Exec.move I s 6 3)).weaken ?_,?_⟩
    · rw [Test.cost,h.top,h.pivot];omega
    constructor <;> simp [Frame.put,Function.update,h.one,h.top,h.zero,h.out]
  have hg : Test.eval (k:=8) ⟨.less,3,6⟩ s = false := by
    simp [Test.eval,h.top,h.pivot,compareInt,he]
  rw [min_eq_left (le_of_not_gt he)]
  exact ⟨_,(Exec.no hg (Exec.skip _)).weaken (by rw [Test.cost,h.top,h.pivot];omega),h⟩

def route (b : Bool) : Block 8 := if b then .atom (.intMove 3 6) else .atom (.intMove 4 6)
def first (b : Bool) (x : ℕ) := if b then 0 else x
def count (b : Bool) (x n : ℕ) := if b then x else n-x
def select (b : Bool) (x : ℕ) (I : Input) := if b then I.toList.take x else I.toList.drop x

theorem select_eq (I : Input) (b : Bool) (x : ℕ) :
    window I (first b (min x I.size)) (count b (min x I.size) I.size) = select b x I := by
  by_cases hh : x ≤ I.size
  · rw [min_eq_left hh]
    cases b
    · simp [first,count,window,select,List.take_of_length_le]
    simp [first,count,window,select]
  rw [min_eq_right (by omega)]
  cases b
  · simp [first,count,window,select,le_of_not_ge hh]
  simp [first,count,window,select,List.take_of_length_le (by simpa using le_of_not_ge hh : I.toList.length ≤ x)]

theorem route_spec (h : At I x s) (ht : I.size ≤ T) (hx : x ≤ I.size) (b : Bool) :
    ∃ t, Exec I (route b) s t (2*Q T+1) ∧ Reading t (first b x) (count b x I.size) ∧ t.out = [] := by
  have hh := small (show x ≤ T+1 by omega)
  cases b
  · refine ⟨_,(Exec.move I s 4 6).weaken (by rw [h.pivot];omega),?_,h.out⟩
    constructor <;> simp [Frame.put,Function.update,first,count,h.one,h.top,h.pivot,Nat.add_sub_of_le hx]
  refine ⟨_,(Exec.move I s 3 6).weaken (by rw [h.pivot];omega),?_,h.out⟩
  constructor <;> simp [Frame.put,Function.update,first,count,h.one,h.pivot,h.zero]

def port (b : Bool) (c : Index) := init ▷ pivot c ▷ clip ▷ route b ▷ stream
def quota (T : ℕ) := 200*(T+1)*Q T ^ 3
def fee (T : ℕ) := 10000*(T+1)*Q T ^ 3

theorem port_spec (ht : inputLength I ≤ T) (hg : Good c I) (b : Bool) :
    ∃ t, Exec I (port b c) {} t (quota T) ∧ t.out.reverse = select b (index c I) I := by
  have hl := (Height.words_le I).trans ht
  obtain ⟨u,hu,ha,hx⟩ := pivot_spec hl hg
  obtain ⟨v,hv,hv'⟩ := clip_spec ha hl hx
  obtain ⟨z,hz,hz',ho⟩ := route_spec hv' hl (min_le_right ..) b
  let i := first b (min (index c I) I.size)
  let n := count b (min (index c I) I.size) I.size
  have hi : i+n ≤ I.size := by unfold i n first count;split <;> omega
  obtain ⟨t,hs,hh⟩ := stream_spec hz' hi hl
  refine ⟨_,((init_spec hl).seq (hu.seq (hv.seq (hz.seq hs)))).weaken ?_,?_⟩
  · have hp := stream_price ht hi
    have := cube T
    have := pos T
    have he : Q T^3 ≤ (T+1)*Q T^3 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hm := Nat.mul_le_mul_left (T+1) (cube T)
    rw [quota,mul_assoc 200]
    rw [mul_assoc 22] at hp
    unfold i n at hp
    omega
  rw [hh,ho,List.reverse_nil,List.nil_append,select_eq]

theorem penalty_le (c : Index) (b : Bool) (_hg : Good c I) :
    penalty (port b c).program ≤ 48 := by
  unfold penalty
  have hh : (port b c).program.code.size ≤ 64 := by
    simp only [Block.program,List.size_toArray,List.length_append,code_len,List.length_singleton]
    cases b <;> cases c <;> simp [port,init,pivot,clip,route,stream,len]
  have ht := Height.width_mono hh
  rw [show bits (64:ℕ) = 8 by rfl] at ht
  omega

theorem fee_le (T : ℕ) : fee T ≤ 128*billed T := by
  have he : Q T ≤ 5*(T.size+1) := by unfold Q;omega
  apply (Nat.mul_le_mul_left (10000*(T+1)) (Nat.pow_le_pow_left he 3)).trans
  rw [mul_pow,billed]
  rw [mul_mul_mul_comm,mul_assoc 16384,← mul_assoc 128]
  exact Nat.mul_le_mul_right _ (by decide)

theorem port_call (ht : inputLength I ≤ T) (hg : Good c I) (b : Bool) :
    ∃ t, Call (port b c).program I (select b (index c I) I) t ∧ t ≤ fee T := by
  obtain ⟨u,hu,ho⟩ := port_spec ht hg b
  obtain ⟨ha,hv,hc⟩ := executes hu
  have hh := Call.of_run ha
  rw [hv,ho] at hh
  refine ⟨_,hh,hc.trans ?_⟩
  have hp := Nat.mul_le_mul_left (quota T) (penalty_le c b hg)
  have he : 0 < (T+1)*Q T^3 := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))
  rw [timeBound,fee,mul_assoc 10000]
  unfold quota at *
  rw [mul_assoc 200] at hp ⊢
  omega

end DSA.RAM.Peak.Pipeline.Bank
