/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMNominalData

@[expose] public section

namespace DSA.RAM.Peak.Nominal
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

variable {n b N i j B : ℕ} {F : Table n b N} {m s t : Mem} {I : Words}

def lookup (d : ℕ) (e : E) := E.get (addr d e)

theorem readAt {a : E} {d x : ℕ} (u : Term B I m a i)
    (h : m (loc d i) = x) : Term B I m (lookup d a) x := (at_loc u d).get h

def record (d : ℕ) (x : E) := set (addr d (reg 65)) x
def member := record 15 (lookup 9 (reg 65)) ▷ record 16 (lookup 11 (reg 65)) ▷
  record 17 (lookup 10 (reg 65))
def individual := record 15 (reg 66) ▷ record 16 (.lit 0) ▷ record 17 (.lit 1) ▷
  set (addr 18 (reg 66)) (reg 65) ▷ inc 66

def mapOne := branch .equal (lookup 31 (reg 65)) (.lit 0) member individual
def index := set (.lit 66) (reg 5) ▷ scan 65 (reg 10) mapOne
def mapCost (n : ℕ) := 1+(1+(n*(6+1+1)+1))

def note (F : Table n b N) (k : Fin n) (m : Mem) :=
  write (write (write m (loc 15 k.val) (F.owner k)) (loc 16 k.val) (F.num k))
    (loc 17 k.val) (F.den k)

structure MapState (F : Table n b N) (i : ℕ) (m : Mem) : Prop where
  input : F.Input m
  current : m 65 = i
  count : m 66 = F.next i
  output : ∀ k : Fin n, k.val < i → m (loc 15 k.val) = F.owner k ∧
    m (loc 16 k.val) = F.num k ∧ m (loc 17 k.val) = F.den k
  inverse : ∀ k : Fin n, k.val < i → F.h k ≠ 0 → m (loc 18 (F.next k.val)) = k.val

theorem note_input (h : F.Input m) (k : Fin n) : F.Input (note F k m) :=
  ((h.column _ _ (by decide) (by decide)).column _ _ (by decide) (by decide)).column _ _
    (by decide) (by decide)

theorem note_reg (F : Table n b N) (m : Mem) (k : Fin n) (hj : j < 128) :
    note F k m j = m j := by
  unfold note
  rw [write_ne (by unfold loc;omega),write_ne (by unfold loc;omega),write_ne (by unfold loc;omega)]

theorem note_out (h : MapState F i m) (hi : i < n) (k : Fin n) (hk : k.val < i+1) :
    let t := note F ⟨i,hi⟩ m
    t (loc 15 k.val) = F.owner k ∧ t (loc 16 k.val) = F.num k ∧ t (loc 17 k.val) = F.den k := by
  dsimp only [note]
  by_cases he : k.val = i
  · subst i
    rw [write_ne (by unfold loc;omega),write_ne (by unfold loc;omega),write_eq,
      write_ne (by unfold loc;omega),write_eq,write_eq]
    exact ⟨rfl,rfl,rfl⟩
  have hh (d : ℕ) (hd : d ≤ 17) : note F ⟨i,hi⟩ m (loc d k.val) = m (loc d k.val) := by
    unfold note
    rw [write_ne (by unfold loc;dsimp;omega),write_ne (by unfold loc;dsimp;omega),
      write_ne (by unfold loc;dsimp;omega)]
  exact ⟨(hh 15 (by decide)).trans (h.output k (by omega)).1,
    (hh 16 (by decide)).trans (h.output k (by omega)).2.1,
    (hh 17 (by decide)).trans (h.output k (by omega)).2.2⟩

theorem note_inv (F : Table n b N) (m : Mem) (k : Fin n) (j : ℕ) :
    note F k m (loc 18 j) = m (loc 18 j) := by
  unfold note
  rw [write_ne (by unfold loc;omega),write_ne (by unfold loc;omega),write_ne (by unfold loc;omega)]

theorem member_run (I : Words) (v : F.Room B) (h : MapState F i m) (hi : i < n)
    (hz : F.h ⟨i,hi⟩ = 0) : Runs B I member m (note F ⟨i,hi⟩ m) 3 := by
  let k : Fin n := ⟨i,hi⟩
  let u := write m (loc 15 i) (F.owner k)
  let r := write u (loc 16 i) (F.num k)
  obtain ⟨ha,hb,hc⟩ := h.input.inverse k hz
  have h₀ := register (B := B) (I := I) h.current
  have h₁ := (at_loc h₀ 15).save (readAt h₀ ha) ((v.id k).le.trans v.length)
  have he : u 65 = i := (write_ne (by unfold loc;omega) _ _).trans h.current
  have h₀' := register (B := B) (I := I) he
  have hu : u (loc 11 i) = F.num k := (write_ne (by unfold loc;omega) _ _).trans hb
  have h₂ := (at_loc h₀' 16).save (readAt h₀' hu) (v.offsets k).1
  have he' : r 65 = i := (write_ne (by unfold loc;omega) _ _).trans he
  have hr : r (loc 10 i) = F.den k := by
    unfold r u
    rw [write_ne (by unfold loc;omega),write_ne (by unfold loc;omega),hc]
  have h₀'' := register (B := B) (I := I) he'
  have h₃ := (at_loc h₀'' 17).save (readAt h₀'' hr) (v.offsets k).2
  have hh := h₁.seq (h₂.seq h₃)
  exact hh

theorem individual_run (I : Words) (v : F.Room B) (h : MapState F i m) (hi : i < n)
    (hz : F.h ⟨i,hi⟩ ≠ 0) :
    Runs B I individual m
      (write (write (note F ⟨i,hi⟩ m) (loc 18 (F.next i)) i) 66 (F.next i+1)) 5 := by
  let k : Fin n := ⟨i,hi⟩
  let u := write m (loc 15 i) (F.owner k)
  let r := write u (loc 16 i) (F.num k)
  let t := note F k m
  obtain ⟨ha,hb,hc⟩ := v.single k hz
  have h₀ := register (B := B) (I := I) h.current
  have h₁ := (at_loc h₀ 15).save (register (h.count.trans ha.symm)) ((v.id k).le.trans v.length)
  have he : u 65 = i := (write_ne (by unfold loc;omega) _ _).trans h.current
  have h₂ := (at_loc (register (B := B) (I := I) he) 16).save
    ((lit 0).eq hb.symm) (v.offsets k).1
  have he' : r 65 = i := (write_ne (by unfold loc;omega) _ _).trans he
  have h₃ := (at_loc (register (B := B) (I := I) he') 17).save
    ((lit 1).eq hc.symm) (v.offsets k).2
  have ht : t 65 = i := (note_reg _ _ _ (by decide)).trans h.current
  have hu : t 66 = F.next i := (note_reg _ _ _ (by decide)).trans h.count
  have h₄ := (at_loc (register (B := B) (I := I) hu) 18).save (register ht) (hi.le.trans v.jobs)
  have he'' : write t (loc 18 (F.next i)) i 66 = F.next i :=
    (write_ne (by unfold loc;omega) _ _).trans hu
  have hx : F.next i < B := by rw [← show F.owner k = F.next i from ha];exact (v.id k).trans_le v.length
  have h₅ := bump (I := I) he'' hx
  have hh := h₁.seq (h₂.seq (h₃.seq (h₄.seq h₅)))
  exact hh

end DSA.RAM.Peak.Nominal
