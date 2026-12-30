/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMNominalHistogram

@[expose] public section

namespace DSA.RAM.Peak.Nominal
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

variable {n b N i j B : ℕ} {F : Table n b N} {m s t : Mem} {I : Words}

def accumulate := record 23 (reg 67) ▷ set (.lit 67) (reg 67 + lookup 22 (reg 65))
def compress := zero 67 ▷ scan 65 amount accumulate
def compressCost (n : ℕ) := 1+(1+(2*n*(2+1+1)+1))

structure Prefix (F : Table n b N) (i : ℕ) (m : Mem) : Prop where
  data : Merged F m
  hist : HasCounts m n (fun j => tally F.left N j + tally F.right N j)
  pointer : m 65 = i
  sum : m 67 = F.rank i
  lower : ∀ j < i, m (loc 23 j) = F.rank j

theorem Merged.save_rank (h : Merged F m) (j x : ℕ) : Merged F (write m (loc 23 j) x) := by
  refine ⟨h.data.change _ _ (.inr ⟨23,j,rfl,by decide,by decide⟩),?_⟩
  intro k
  rw [write_ne (by unfold loc;omega),write_ne (by unfold loc;omega),
    write_ne (by unfold loc;omega)]
  exact h.row k

theorem accumulate_one (I : Words) (v : F.Room B) (h : Prefix F i m) (hi : i < 2*n) :
    ∃ t, Runs B I accumulate m t 2 ∧ t 65 = i ∧ Prefix F (i+1) (write t 65 (i+1)) := by
  let u := write m (loc 23 i) (F.rank i)
  have he : u 65 = i := (write_ne (by unfold loc;omega) _ _).trans h.pointer
  have hh : u 67 = F.rank i := (write_ne (by unfold loc;omega) _ _).trans h.sum
  have hz : u (loc 22 i) = tally F.left N i + tally F.right N i :=
    (write_ne (by unfold loc;omega) _ _).trans (h.hist i hi)
  have ha := (at_loc (register (I := I) h.pointer) 23).save (register h.sum) (rank_le v _)
  have hb := (((register (I := I) hh).add (readAt (register he) hz)).eq
    (rank_next F i).symm).assign 67 (rank_le v _)
  have hc := ha.seq hb
  refine ⟨_,hc,(write_ne (by decide) _ _).trans he,
    ((h.data.save_rank _ _).reg _ (.inr rfl)).reg _ (.inl rfl),?_,write_eq ..,?_,?_⟩
  · intro j hj
    unfold u
    rw [write_ne (by unfold loc;omega),write_ne (by unfold loc;omega),
      write_ne (by unfold loc;omega)]
    exact h.hist j hj
  · rw [write_ne (by decide),write_eq]
  intro j hj
  unfold u
  rw [write_ne (by unfold loc;omega),write_ne (by unfold loc;omega)]
  by_cases he' : j = i
  · rw [he',write_eq]
  rw [write_ne (by unfold loc;omega),h.lower _ (by omega)]

theorem compress_run (I : Words) (v : F.Room B) (h : Merged F m)
    (hz : HasCounts m n (fun j => tally F.left N j + tally F.right N j)) :
    ∃ t, Runs B I compress m t (compressCost n) ∧ Prefix F (2*n) t := by
  have init : Prefix F 0 (write (write m 67 0) 65 0) := by
    refine ⟨(h.reg _ (.inr rfl)).reg _ (.inl rfl),?_,write_eq ..,?_,fun _ hj =>
      (Nat.not_lt_zero _ hj).elim⟩
    · intro j hj
      rw [write_ne (by unfold loc;omega),write_ne (by unfold loc;omega)]
      exact hz j hj
    rw [write_ne (by decide),write_eq,rank_zero]
  obtain ⟨t,ht,hu⟩ := scanning (b := amount) (Prefix F)
    (fun _ _ _ a => ⟨a.pointer,(lit 2).mul (register a.data.data.input.jobs)⟩)
    (Nat.le_of_succ_le v.count) (fun _ hi _ a => accumulate_one I v a hi) init
  exact ⟨t,((lit 0).assign 67 (Nat.zero_le B)).seq ht,hu⟩

def prepare := index ▷ merge ▷ histogram ▷ compress
def prepCost (n N : ℕ) := mapCost n + (mergeCost N + (histCost n N + compressCost n))

theorem prepare_run (I : Words) (v : F.Room B) (h : F.Input m) :
    ∃ t, Runs B I prepare m t (prepCost n N) ∧ Prefix F (2*n) t := by
  obtain ⟨_,hu,hs⟩ := map_run I v h
  obtain ⟨_,hw,hm⟩ := merge_run I v (indexed v hs)
  have hr : Merged F _ := ⟨hm.data,fun k => hm.earlier k k.isLt⟩
  obtain ⟨_,hh,hg,hz⟩ := hist_run I v hr
  obtain ⟨_,ht,hy⟩ := compress_run I v hg hz
  exact ⟨_,hu.seq (hw.seq (hh.seq ht)),hy⟩

end DSA.RAM.Peak.Nominal
