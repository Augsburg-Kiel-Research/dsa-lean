/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMInitHeader
@[expose] public section

namespace DSA.RAM.Peak.Init
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block
set_option maxRecDepth 8192

variable {n d B j : ℕ} [Nonempty (Fin n)] {X : Instance (Fin n)} {m t : Mem} {I : Words}

def capacity := E.lit 4 * reg 62
def constantCode := set (.lit 0) capacity ▷ set (.lit 8) (capacity * reg 18) ▷
  set (.lit 11) (capacity * (reg 18 / cube (reg 64))) ▷
  set (.lit 12) (capacity * (reg 18 / sixth (reg 64))) ▷
  set (.lit 32) (capacity * (reg 18 / reg 64)) ▷
  set (.lit 33) (E.lit 3 * reg 62 * (reg 18 / reg 64))

structure Constants (X : Instance (Fin n)) (d : ℕ) (m : Mem) : Prop where
  row : m 0 = 4*Restore.multiplier X d
  scale : m 8 = factor X d
  cube : m 11 = 4*Restore.multiplier X d*q d^15
  sixth : m 12 = 4*Restore.multiplier X d*q d^12
  level : m 32 = 4*Restore.multiplier X d*q d^17
  mark : m 33 = 3*Restore.multiplier X d*q d^17

omit [Nonempty (Fin n)] in
theorem HeaderState.cap (p : HeaderState X d B m) :
    Term B I m capacity (4*Restore.multiplier X d) :=
  (lit 4).mul (register p.peak)

omit [Nonempty (Fin n)] in
theorem HeaderState.quotient (p : HeaderState X d B m) (hd : 0 < d) {e : E}
    (hj : j ≤ 18) (u : Term B I m e (q d^j)) :
    Term B I m (reg 18 / e) ((q d)^(18-j)) := by
  have hp : 0 < q d^j := Nat.pow_pos (positive hd)
  apply ((register p.denominator).div u hp).eq
  conv_lhs => lhs;rw [← Nat.sub_add_cancel hj,pow_add]
  exact Nat.mul_div_cancel _ hp

omit [Nonempty (Fin n)] in
theorem HeaderState.level (p : HeaderState X d B m) (hd : 0 < d) :
    Term B I m (reg 18 / reg 64) ((q d)^17) :=
  p.quotient hd (by decide : 1 ≤ 18) ((register p.recip).eq (pow_one _).symm)

omit [Nonempty (Fin n)] in
theorem Space.coeff (h : Space n d B) (X : Instance (Fin n)) (hd : 0 < d) (hj : j ≤ 18) :
    4*Restore.multiplier X d*q d^j ≤ B :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (positive hd) hj)).trans (h.factor X hd)

theorem constant_run (hd : 0 < d) (h : Space n d B) (u : HeaderState X d B m)
    (a : Positions n d m) :
    ∃ t, Runs B (data X d) constantCode m t 6 ∧ HeaderState X d B t ∧
      Positions n d t ∧ Constants X d t ∧ ∀ j, clear j → t j = m j := by
  let P := Restore.multiplier X d
  have h0 : 4*P ≤ B := by simpa using h.coeff X hd (by decide : 0 ≤ 18)
  have hl := h.coeff X hd (by decide : 17 ≤ 18)
  have hc : 3*P*q d^17 ≤ B :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right P (by decide : 3 ≤ 4))).trans hl
  have v := u.update 0 (4*P)
  have w := v.update 8 (factor X d)
  have x := w.update 11 (4*P*q d^15)
  have y := x.update 12 (4*P*q d^12)
  have z := y.update 32 (4*P*q d^17)
  have hu := (u.cap (I := data X d)).assign 0 h0
  have hv := ((v.cap (I := data X d)).mul (register v.denominator)).assign 8 (h.factor X hd)
  have hw := ((w.cap (I := data X d)).mul (w.quotient hd (by decide : 3 ≤ 18)
    (cubeTerm (register w.recip)))).assign 11 (h.coeff X hd (by decide : 15 ≤ 18))
  have hx := ((x.cap (I := data X d)).mul (x.quotient hd (by decide : 6 ≤ 18)
    (sixthTerm (register x.recip)))).assign 12 (h.coeff X hd (by decide : 12 ≤ 18))
  have hy := ((y.cap (I := data X d)).mul (y.level hd)).assign 32 hl
  have hz := (((lit (I := data X d) 3).mul (register z.peak)).mul (z.level hd)).assign 33 hc
  have hs := hu.seq (hv.seq (hw.seq (hx.seq (hy.seq hz))))
  unfold constantCode
  refine ⟨_,hs,z.update 33 _,?_,?_,?_⟩
  · constructor <;> simp [write,a.time,a.high,a.rows,a.base,a.pointer,a.free]
  · constructor <;> simp [write,P,factor,scale]
  intro j hj
  unfold clear at hj
  repeat rw [write_ne (by omega)]

def initCode := generate ▷ round ▷ headerCode ▷ positionCode ▷ constantCode
def initCost (d : ℕ) := genCost d + (roundCost d + (6+(6+6)))

structure Initial (X : Instance (Fin n)) (d B : ℕ) (m : Mem) : Prop where
  header : HeaderState X d B m
  positions : Positions n d m
  constants : Constants X d m
  zero : ∀ j, clear j → m j = 0

theorem init_run (X : Instance (Fin n)) (hd : 0 < d) (h : Space n d B) (hb : B = bound n d) :
    ∃ t, Runs B (data X d) initCode Order.blank t (initCost d) ∧ Initial X d B t := by
  obtain ⟨u,hu,pu,fu⟩ := generate_run X hd h
  obtain ⟨v,hv,pv,he,fv⟩ := round_run (data X d) h hd pu
  obtain ⟨w,hw,pw,fw⟩ := header_run X hd h hb pv he
  obtain ⟨x,hx,px,ax,fx⟩ := position_run h pw
  obtain ⟨y,hy,py,ay,cy,fy⟩ := constant_run hd h px ax
  refine ⟨_,hu.seq (hv.seq (hw.seq (hx.seq hy))),py,ay,cy,?_⟩
  intro j hj
  rw [fy j hj,fx j hj,fw j hj]
  unfold clear at hj
  rw [fv j (by omega) (by omega) (by omega) (by omega),fu j (by omega) (by omega)]
  rfl

end DSA.RAM.Peak.Init
