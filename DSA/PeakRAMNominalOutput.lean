/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMNominalRank

@[expose] public section

namespace DSA.RAM.Peak.Nominal
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

/-! The output has two consecutive parts. The first is a complete
input to the exact optimizer. The second becomes a decoder input on
insertion of the optimizer response after its five header words. -/

variable {n b N i j B : ℕ} {F : Table n b N} {m s t : Mem} {I : Words}

def emitReg (k : ℕ) := emit (reg k)
def emitColumn (k d : ℕ) := emitMany (reg k) (lookup d (reg 7))
def emitRank (d : ℕ) := emitMany (reg 66) (lookup 23 (lookup d (reg 7)))
def emitFirst := emitReg 66 ▷ emit (.lit 0) ▷ emitRank 19 ▷ emitRank 20 ▷ emitColumn 66 21
def emitLast := emitReg 10 ▷ emitReg 66 ▷ emitReg 62 ▷ emitReg 63 ▷ emitReg 64 ▷
  emitColumn 10 15 ▷ emitColumn 10 16 ▷ emitColumn 10 17

def firstCost (N : ℕ) := 1+(1+(printCost N+(printCost N+printCost N)))
def lastCost (n : ℕ) := 1+(1+(1+(1+(1+(printCost n+(printCost n+printCost n))))))

theorem print_reg {x : ℕ} (I : Words) (B : ℕ) (h : m j = x)
    (hj : j ≠ 7 := by decide) (hf : Fit (reg j) := by decide) :
    Prints B I (emitReg j) m [↑x] 1 :=
  print_one (fun _ ht => register ((ht _ hj).trans h)) hf

theorem print_col {r d : ℕ} {x : Fin N → ℕ} (I : Words) (hn : N ≤ B)
    (hk : m r = N) (hx : ∀ i, m (loc d i.val) = x i)
    (hr : r ≠ 7 := by decide) (fa : Fit (lookup d (reg 7)) := by decide)
    (fb : Fit (reg r) := by decide) :
    Prints B I (emitColumn r d) m (output x) (printCost N) := by
  apply print_many hn (fun _ ht => register ((ht _ hr).trans hk)) _ fa fb
  intro t ht i he
  exact readAt (register he) ((ht _ (by unfold loc;omega)).trans (hx i))

theorem print_rank {d : ℕ} {x : Fin N → ℕ} (I : Words) (v : F.Room B) (h : Prefix F (2*n) m)
    (hx : ∀ i, m (loc d i.val) = x i) (hl : ∀ i, x i < 2*n)
    (fa : Fit (lookup 23 (lookup d (reg 7))) := by decide) :
    Prints B I (emitRank d) m (output fun i => F.rank (x i)) (printCost N) := by
  apply print_many v.length
    (fun _ ht => register ((ht _ (by decide : 66 ≠ 7)).trans h.data.data.count)) _ fa
  intro t ht i he
  have hh : t (loc d i.val) = x i := (ht _ (by unfold loc;omega)).trans (hx i)
  have hc : t (loc 23 (x i)) = F.rank (x i) :=
    (ht _ (by unfold loc;omega)).trans (h.lower _ (hl i))
  exact readAt (readAt (register he) hh) hc

def Table.problem (F : Table n b N) :=
  [(N:ℤ),0] ++ (output (fun i => F.rank (F.left i)) ++
    (output (fun i => F.rank (F.right i)) ++ output F.height))

def Table.back (F : Table n b N) :=
  [(n:ℤ),↑N,↑F.p,↑F.D,↑F.q] ++ (output F.owner ++ (output F.num ++ output F.den))

theorem print_first (I : Words) (v : F.Room B) (h : Prefix F (2*n) m) :
    Prints B I emitFirst m F.problem (firstCost N) := by
  have ha := print_reg I B h.data.data.count
  have hb : Prints B I (emit (.lit 0)) m [↑(0:ℕ)] 1 := print_one (fun _ _ => lit 0)
  have hc := print_rank (d := 19) (x := F.left) I v h
    (fun i => (h.data.row i).1) (fun i => (v.endpoints i).1)
  have hd := print_rank (d := 20) (x := F.right) I v h
    (fun i => (h.data.row i).2.1) (fun i => (v.endpoints i).2)
  have he := print_col (d := 21) (x := F.height) I v.length h.data.data.count
    (fun i => (h.data.row i).2.2)
  have hh := ha.seq (hb.seq (hc.seq (hd.seq he)))
  exact hh

theorem print_last (I : Words) (v : F.Room B) (h : Prefix F (2*n) m) :
    Prints B I emitLast m F.back (lastCost n) := by
  have hs := h.data.data
  have hf := hs.input
  have ha := print_reg I B hf.jobs
  have hb := print_reg I B hs.count
  have hc := print_reg I B hf.peak
  have hd := print_reg I B hf.degree
  have he := print_reg I B hf.reciprocal
  have hu := print_col (d := 15) (x := F.owner) I v.jobs hf.jobs (fun i => (hs.output i).1)
  have hv := print_col (d := 16) (x := F.num) I v.jobs hf.jobs (fun i => (hs.output i).2.1)
  have hw := print_col (d := 17) (x := F.den) I v.jobs hf.jobs (fun i => (hs.output i).2.2)
  have hh := ha.seq (hb.seq (hc.seq (hd.seq (he.seq (hu.seq (hv.seq hw))))))
  exact hh

def assemble := prepare ▷ emitFirst ▷ emitLast
def cost (n N : ℕ) := prepCost n N + (firstCost N+lastCost n)

theorem assemble_run (I : Words) (v : F.Room B) (h : F.Input m) :
    ∃ t, Emits B I assemble m t (F.problem ++ F.back) (cost n N) := by
  obtain ⟨r,hr,hu⟩ := prepare_run I v h
  have hp := (print_first I v hu).seq (print_last I v hu)
  obtain ⟨_,ht,_⟩ := hp r (fun _ _ => rfl)
  exact ⟨_,lead hr ht⟩

theorem cost_bound (hn : N ≤ n) : cost n N ≤ 100*(n+1) := by
  unfold cost prepCost mapCost mergeCost histCost clearCost addCost compressCost
    firstCost lastCost printCost
  omega

end DSA.RAM.Peak.Nominal
