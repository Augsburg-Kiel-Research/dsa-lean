/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMInitRound
@[expose] public section

namespace DSA.RAM.Peak.Init
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block
set_option maxRecDepth 8192

variable {n d B : ℕ} [Nonempty (Fin n)] {X : Instance (Fin n)} {m t : Mem} {I : Words}

def cube (a : E) := a*a*a
def sixth (a : E) := cube a * cube a

omit [Nonempty (Fin n)] in
theorem cubeTerm {a : E} {x : ℕ} (u : Term B I m a x) : Term B I m (cube a) (x^3) :=
  ((u.mul u).mul u).eq (by ring)

omit [Nonempty (Fin n)] in
theorem sixthTerm {a : E} {x : ℕ} (u : Term B I m a x) : Term B I m (sixth a) (x^6) :=
  ((cubeTerm u).mul (cubeTerm u)).eq (pow_add x 3 3).symm

def boundary := power ((E.size Order.jobs + sixth (reg 12) + E.lit 7) * E.lit 24 * E.lit 10000)
def width := power (E.lit 2 * E.size (Order.amount + E.lit 1))

theorem boundaryTerm (p : Params d m) (hb : B = bound n d) :
    Term B (data X d) m boundary B := by
  have he : 2^((n.size+(Restore.degree d)^6+7)*24*10000) = B := by
    rw [hb,bound,budget,Restore.radius,← pow_mul,← pow_mul,mul_assoc _ 24 10000]
  have u := jobs (B := B) (X := X) (d := d) (m := m)
  exact (((((u.size.add (sixthTerm (register p.degree))).add (lit 7)).mul
    (lit 24)).mul (lit 10000)).pow he.le).eq he

theorem widthTerm (h : Space n d B) : Term B (data X d) m width (unit n) :=
  ((lit 2).mul ((((lit 2).mul jobs).add (lit 1)).size)).pow ((unit_le n).trans h.horizon)

def headerCode := set (.lit 65) boundary ▷ set (.lit 60) width ▷ set (.lit 62) peakWord ▷
  set (.lit 63) (reg 12) ▷ set (.lit 64) (reg 19) ▷ set (.lit 10) Order.jobs

structure HeaderState (X : Instance (Fin n)) (d B : ℕ) (m : Mem) : Prop where
  count : m 10 = n
  denominator : m 18 = q d ^ 18
  width : m 60 = unit n
  height : m 61 = Nominal.boxHeight d
  peak : m 62 = Restore.multiplier X d
  degree : m 63 = Restore.degree d
  recip : m 64 = q d
  boundary : m 65 = B

def clear (j : ℕ) := j = 1 ∨ j = 30 ∨ j = 34 ∨ (54 ≤ j ∧ j ≤ 56) ∨ 128 ≤ j

omit [Nonempty (Fin n)] in
theorem HeaderState.keep (p : HeaderState X d B m)
    (h : ∀ i, i = 10 ∨ i = 18 ∨ (60 ≤ i ∧ i ≤ 65) → t i = m i) :
    HeaderState X d B t :=
  ⟨(h _ (by decide)).trans p.count,(h _ (by decide)).trans p.denominator,
    (h _ (by decide)).trans p.width,(h _ (by decide)).trans p.height,
    (h _ (by decide)).trans p.peak,(h _ (by decide)).trans p.degree,
    (h _ (by decide)).trans p.recip,(h _ (by decide)).trans p.boundary⟩

omit [Nonempty (Fin n)] in
theorem HeaderState.update (p : HeaderState X d B m) (i x : ℕ)
    (h : i ≠ 10 ∧ i ≠ 18 ∧ (i < 60 ∨ 65 < i) := by decide) :
    HeaderState X d B (write m i x) := p.keep fun j hj => write_ne (by omega) _ _

theorem header_run (X : Instance (Fin n)) (hd : 0 < d) (h : Space n d B)
    (hb : B = bound n d) (u : Params d m) (he : m 61 = Nominal.boxHeight d) :
    ∃ t, Runs B (data X d) headerCode m t 6 ∧ HeaderState X d B t ∧
      ∀ j, clear j → t j = m j := by
  have hn := h.jobs
  have hv := h.degree hd
  have v := ((u.update 65 B).update 60 (unit n)).update 62 (Restore.multiplier X d)
  have w := v.update 63 (Restore.degree d)
  have hs := ((boundaryTerm (X := X) u hb).assign 65 le_rfl).seq
    (((widthTerm h).assign 60 ((unit_le n).trans h.horizon)).seq
    (((peakTerm).assign 62 (h.peak X hd)).seq
    (((register v.degree).assign 63 (by omega : Restore.degree d ≤ B)).seq
    (((register w.recip).assign 64 (h.recip hd)).seq
    (jobs.assign 10 (by omega : n ≤ B))))))
  refine ⟨_,hs,?_,?_⟩
  · constructor <;> simp [write,u.den,he]
  intro j hj
  unfold clear at hj
  repeat rw [write_ne (by omega)]

def lastTime := reg 60 * (Order.amount + E.lit 1)
def baseAddr := E.lit 128 + E.lit 32 * (Order.jobs + E.lit 2 * reg 18 + E.lit 2) + E.lit 0
def firstFree := baseAddr + E.lit 3 * Order.jobs
def positionCode := set (.lit 9) lastTime ▷ set (.lit 31) lastTime ▷
  set (.lit 52) (E.lit 2 * reg 18 + E.lit 1) ▷ set (.lit 96) baseAddr ▷
  set (.lit 57) firstFree ▷ set (.lit 58) firstFree

structure Positions (n d : ℕ) (m : Mem) : Prop where
  time : m 9 = horizon n
  high : m 31 = horizon n
  rows : m 52 = Init.rows d+1
  base : m 96 = basePtr n (Init.rows d)
  pointer : m 57 = afterTmp n (Init.rows d)
  free : m 58 = afterTmp n (Init.rows d)

theorem HeaderState.lastTime (p : HeaderState X d B m) :
    Term B (data X d) m Init.lastTime (horizon n) :=
  (register p.width).mul (((lit 2).mul jobs).add (lit 1))

theorem HeaderState.baseAddr (p : HeaderState X d B m) :
    Term B (data X d) m Init.baseAddr (basePtr n (rows d)) :=
  ((lit 128).add ((lit 32).mul ((jobs.add ((lit 2).mul (register p.denominator))).add
    (lit 2)))).add (lit 0)

theorem HeaderState.firstFree (p : HeaderState X d B m) :
    Term B (data X d) m Init.firstFree (afterTmp n (rows d)) :=
  p.baseAddr.add ((lit 3).mul jobs)

theorem position_run (h : Space n d B) (u : HeaderState X d B m) :
    ∃ t, Runs B (data X d) positionCode m t 6 ∧ HeaderState X d B t ∧ Positions n d t ∧
      ∀ j, clear j → t j = m j := by
  have hf : afterTmp n (rows d) ≤ B := (Nat.le_add_right ..).trans h.stack
  have hb : basePtr n (rows d) ≤ B := (Nat.le_add_right ..).trans hf
  have v := u.update 9 (horizon n)
  have w := v.update 31 (horizon n)
  have x := w.update 52 (rows d+1)
  have y := x.update 96 (basePtr n (rows d))
  have z := y.update 57 (afterTmp n (rows d))
  have hs := (u.lastTime.assign 9 h.horizon).seq ((v.lastTime.assign 31 h.horizon).seq
    (((((lit 2).mul (register w.denominator)).add (lit 1)).assign 52 h.count).seq
    ((x.baseAddr.assign 96 hb).seq ((y.firstFree.assign 57 hf).seq (z.firstFree.assign 58 hf)))))
  refine ⟨_,hs,z.update 58 _,?_,?_⟩
  · constructor <;> simp [write,rows]
  intro j hj
  unfold clear at hj
  repeat rw [write_ne (by omega)]

end DSA.RAM.Peak.Init
