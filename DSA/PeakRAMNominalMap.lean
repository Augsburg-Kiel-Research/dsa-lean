/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMNominalIndex

@[expose] public section

namespace DSA.RAM.Peak.Nominal
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

variable {n b N i j B : ℕ} {F : Table n b N} {m s t : Mem} {I : Words}

theorem map_step (I : Words) (v : F.Room B) (h : MapState F i m) (hi : i < n) :
    ∃ t, Runs B I mapOne m t 6 ∧ t 65 = i ∧ MapState F (i+1) (write t 65 (i+1)) := by
  let k : Fin n := ⟨i,hi⟩
  have ht := (readAt (register (B := B) (I := I) h.current) (h.input.code k)).equal (lit 0)
  have he := (note_reg F m k (by decide : 65 < 128)).trans h.current
  have hv := note_input h.input k
  by_cases hz : F.h k = 0
  · have hh := ht.use (d := individual) hz ((member_run I v h hi hz).weaken (by decide : 3 ≤ 5))
    refine ⟨_,hh,he,hv.register _ (by decide) (by decide),write_eq ..,?_,?_,?_⟩
    · rw [write_ne (by decide),note_reg _ _ _ (by decide),h.count,Table.next,Table.next,
        before_next F.h hi,ite_eq_left hz,add_zero]
    · intro l hl
      rw [write_ne (by unfold loc;omega),write_ne (by unfold loc;omega),
        write_ne (by unfold loc;omega)]
      exact note_out h hi l hl
    intro l hl hx
    have hne : l.val ≠ i := fun hh => hx (by rw [show l = k by exact Fin.ext hh];exact hz)
    rw [write_ne (by unfold loc;omega),note_inv,h.inverse l (by omega) hx]
  have hh := ht.miss (c := member) hz (individual_run I v h hi hz)
  refine ⟨_,hh,?_,((hv.column _ _ (by decide) (by decide)).register _ (by decide)
    (by decide)).register _ (by decide) (by decide),write_eq ..,?_,?_,?_⟩
  · rw [write_ne (by decide),write_ne (by unfold loc;omega),he]
  · rw [write_ne (by decide),write_eq,Table.next,Table.next,before_next F.h hi,
      ite_eq_right hz,add_assoc]
  · intro l hl
    have hp (d : ℕ) (hd : d ≤ 17) :
        write (write (write (note F k m) (loc 18 (F.next i)) i) 66 (F.next i+1)) 65 (i+1)
          (loc d l.val) = note F k m (loc d l.val) := by
      rw [write_ne (by unfold loc;omega),write_ne (by unfold loc;omega),
        write_ne (by unfold loc;omega)]
    rw [hp 15 (by decide),hp 16 (by decide),hp 17 (by decide)]
    exact note_out h hi l hl
  intro l hl hx
  rw [write_ne (by unfold loc;omega),write_ne (by unfold loc;omega)]
  by_cases hli : l.val = i
  · rw [hli,write_eq]
  have hlt : l.val < i := by omega
  have hj : F.next l.val < F.next i := Nat.add_lt_add_left (before_strict F.h l hx hlt) b
  rw [write_ne (by unfold loc;omega),note_inv,h.inverse l hlt hx]

theorem map_run (I : Words) (v : F.Room B) (h : F.Input m) :
    ∃ t, Runs B I index m t (mapCost n) ∧ MapState F n t := by
  have hg := (register (I := I) h.boxes).assign 66 v.boxes
  have init : MapState F 0 (write (write m 66 b) 65 0) := by
    refine ⟨(h.register _ (by decide) (by decide)).register _ (by decide) (by decide),
      write_eq ..,?_,fun _ hj => (Nat.not_lt_zero _ hj).elim,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
    rw [write_ne (by decide),write_eq,Table.next,before_zero,add_zero]
  obtain ⟨_,ht,hu⟩ := scanning (b := reg 10) (MapState F)
    (fun _ _ _ a => ⟨a.current,register a.input.jobs⟩) v.jobs
    (fun _ hi _ a => map_step I v a hi) init
  exact ⟨_,hg.seq ht,hu⟩

structure Indexed (F : Table n b N) (m : Mem) : Prop where
  input : F.Input m
  count : m 66 = N
  output : ∀ k : Fin n, m (loc 15 k.val) = F.owner k ∧
    m (loc 16 k.val) = F.num k ∧ m (loc 17 k.val) = F.den k
  inverse : ∀ k : Fin n, F.h k ≠ 0 → m (loc 18 (F.next k.val)) = k.val

theorem indexed (v : F.Room B) (h : MapState F n m) : Indexed F m :=
  ⟨h.input,h.count.trans v.final,fun i => h.output i i.isLt,fun i => h.inverse i i.isLt⟩

theorem Indexed.change (h : Indexed F m) (j x : ℕ)
    (hj : (j = 65 ∨ j = 67) ∨ ∃ d k, j = loc d k ∧ 19 ≤ d ∧ d < 31) : Indexed F (write m j x) := by
  have ha (d k : ℕ) (hd : d ≤ 18) : loc d k ≠ j := by
    rcases hj with (rfl|rfl)|⟨d,k,rfl,_,_⟩ <;> unfold loc <;> omega
  refine ⟨?_,?_,?_,?_⟩
  · rcases hj with (rfl|rfl)|⟨d,k,rfl,hd,hd'⟩
    · exact h.input.register _ (by decide) (by decide)
    · exact h.input.register _ (by decide) (by decide)
    exact h.input.column _ _ (by omega) hd'
  · rw [write_ne,h.count]
    rcases hj with (rfl|rfl)|⟨d,k,rfl,_,_⟩ <;> first | decide | unfold loc;omega
  · intro k
    rw [write_ne (ha 15 _ (by decide)),write_ne (ha 16 _ (by decide)),
      write_ne (ha 17 _ (by decide))]
    exact h.output k
  intro k hk
  rw [write_ne (ha 18 _ (by decide)),h.inverse k hk]

end DSA.RAM.Peak.Nominal
