/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMPipelineBack
@[expose] public section

namespace DSA.RAM.Peak.Pipeline
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

/-! A fixed finite RAM chain for the approximation algorithm.

Each Call is an execution from zero state of a single compiled program.
All tape rearrangements are given explicitly by the constructors of
Front, Back and Run. No solution, count, peak, order or fuel is used as
auxiliary input. We charge every transmitted bit, including repeated
reads of input tapes and the final output. Each bit transferred carries
an additional cubic charge for addressing and stream counters.
-/

variable {n : ℕ} {ε : ℚ} {p : Cmd} {I J : Input} {ys : List ℤ} {t w : ℕ}

def empty : Cmd := .atom (.emit 0)

def base (I J : Input) (t : ℕ) := inputLength I + inputLength J + t
def cost (I J : Input) (t w : ℕ) := t + 256*(w+1)*((base I J t).size+1)^3

inductive Run (p : Cmd) (I J : Input) : List ℤ → ℕ → ℕ → Prop where
  | nil {y : List ℤ} {u : ℕ} (h : I.size = 0) (out : Call empty.program I y u) :
    Run p I J y u (inputLength I + inputLength J + volume y)
  | cons {e x r y : List ℤ} {u v z a b : ℕ} (h : I.size ≠ 0)
    (start : Front I J e x u a) (middle : Call p.program x.toArray r v)
    (finish : Back r y z b) :
    Run p I J (e++y) (u+v+z) (a + volume x + b + volume (e++y))

theorem Run.traffic (h : Run p I J ys t w) : w ≤ 4*base I J t := by
  cases h with
  | nil _ hs =>
    have := hs.volume
    unfold base
    omega
  | cons _ hf hm hb =>
    have := hf.traffic
    have := hm.volume
    have := hb.traffic
    rw [volume_append]
    unfold base
    omega

theorem Run.cost_le (h : Run p I J ys t w) : cost I J t w ≤ billed (base I J t) := by
  have hw := h.traffic
  have ht : t ≤ base I J t := Nat.le_add_left ..
  have hg : base I J t + 1 ≤ (base I J t+1)*((base I J t).size+1)^3 :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  have hs := Nat.mul_le_mul_right (((base I J t).size+1)^3)
    (show 256*(w+1) ≤ 1280*(base I J t+1) by omega)
  rw [mul_assoc 1280] at hs
  rw [cost,billed,mul_assoc 16384]
  omega

def Answer (X : Instance (Fin n)) (ε : ℚ) (ys : List ℤ) :=
  ∃ (e : ℤ) (y : Fin n → ℕ) (H : ℝ), ys = e :: output y ∧
    (∀ i, y i ≤ 64*n^2*Height.d ε) ∧ X.Approx (1+ε) (fun i => (2:ℝ)^e * y i) H

theorem nonempty [Nonempty (Fin n)] (hp : Kernel p) (X : Instance (Fin n)) (he : 0 < ε)
    (h1 : ε ≤ 1) :
    ∃ ys t w, Run p (endpoints X) (Height.input X ε) ys t w ∧ Answer X ε ys ∧
      base (endpoints X) (Height.input X ε) t ≤
        rate p * cap (Order.totalLength X ε) (Height.d ε) := by
  have hn : n ≠ 0 := by obtain ⟨i⟩ := ‹Nonempty (Fin n)›;exact (Nat.zero_lt_of_lt i.isLt).ne'
  have hi : (endpoints X).size ≠ 0 := by rw [endpoints,(Sorting.packed _ _).size];omega
  have hd : 1/ε ≤ Height.d ε := Nat.le_ceil _
  obtain ⟨a,b,hf,hb⟩ := front X he
  obtain ⟨r,y,H,t,u,w,hm,hu,ht,hw,hy,hv⟩ := core hp X he h1 hd
  have hm' : Call p.program (encodeInput (Init.data X (Height.d ε))).toList.toArray r t := by
    rw [Array.toArray_toList];exact hm
  have hs := Run.cons (p := p) hi hf hm' hu
  refine ⟨_,_,_,hs,⟨Height.exponent X ε,y,H,rfl,hy,?_⟩,?_⟩
  · have hh : Near.step X (Height.d ε) = (2:ℚ) ^ Height.exponent X ε := by
      rw [Height.exponent,ite_eq_right hn]
      exact Near.dyadic _ _ _
    rw [hh] at hv
    push_cast at hv
    exact hv
  have hl : n ≤ Order.totalLength X ε := by
    unfold Order.totalLength
    have := Height.room X ε
    omega
  apply le_trans _ (allowance_le p hl (Nat.le_add_right (Order.rankLength X) _) (Height.dp he))
  change Order.totalLength X ε + (a+t+u) ≤ _
  unfold allowance
  omega

theorem no_jobs (p : Cmd) (X : Instance (Fin 0)) (he : 0 < ε) :
    ∃ ys t w, Run p (endpoints X) (Height.input X ε) ys t w ∧ Answer X ε ys ∧
      base (endpoints X) (Height.input X ε) t ≤
        rate p * cap (Order.totalLength X ε) (Height.d ε) := by
  have hs := Exec.emit (endpoints X) {} (0 : Fin 32)
  obtain ⟨ha,ho,ht⟩ := executes hs
  have hc := Call.of_run ha
  rw [ho] at hc
  have hi : (endpoints X).size = 0 := (Sorting.packed _ _).size
  have hh := Run.nil (p := p) (J := Height.input X ε) hi hc
  have hu : timeBound empty 3 ≤ 22 := by decide
  refine ⟨_,_,_,hh,⟨0,fun _ => 0,0,?_,fun i => Fin.elim0 i,?_⟩,?_⟩
  · simp [Frame.send,output]
  · refine ⟨⟨le_rfl,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,?_⟩
    rintro T ⟨y,h⟩
    exact mul_nonneg (by positivity) h.nonneg
  have hl : 0 ≤ Order.totalLength X ε := Nat.zero_le _
  apply le_trans _ (allowance_le p hl (Nat.le_add_right (Order.rankLength X) _) (Height.dp he))
  change Order.totalLength X ε + _ ≤ _
  have hx : _ ≤ 22 := ht.trans hu
  have hp : 21 ≤ Sorting.Padding.time (Order.rankLength X) := by
    have hp : 0 < penalty Sorting.Padding.program := Nat.succ_pos _
    have hi := Nat.le_mul_of_pos_right (1000*(Order.rankLength X+1))
      (Nat.pow_pos (Nat.succ_pos ((Order.rankLength X+1).log2+1)) : 0 < ((Order.rankLength X+1).log2+2)^3)
    apply le_trans _ (hi.trans ((Nat.le_mul_of_pos_right _ hp).trans (Nat.le_succ _)))
    omega
  unfold allowance
  omega

theorem theorem3 (hp : Kernel p) (X : Instance (Fin n)) (he : 0 < ε) (h1 : ε ≤ 1) :
    ∃ ys t w, Run p (endpoints X) (Height.input X ε) ys t w ∧ Answer X ε ys ∧
      cost (endpoints X) (Height.input X ε) t w ≤
        time (rate p) (Order.totalLength X ε) ⌈1/ε⌉₊ := by
  have hs : ∃ ys t w, Run p (endpoints X) (Height.input X ε) ys t w ∧ Answer X ε ys ∧
      base (endpoints X) (Height.input X ε) t ≤
        rate p * cap (Order.totalLength X ε) (Height.d ε) := by
    cases n with
    | zero => exact no_jobs p X he
    | succ _ => exact nonempty hp X he h1
  obtain ⟨ys,t,w,h,ha,ht⟩ := hs
  exact ⟨ys,t,w,h,ha,h.cost_le.trans (billed_le (Height.dp he) ht)⟩

end DSA.RAM.Peak.Pipeline
