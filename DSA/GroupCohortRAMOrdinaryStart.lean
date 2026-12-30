/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMOrdinaryState

@[expose] public section

namespace DSA.RAM.Grouping.Catalogue
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v r d x : ℕ} {P Q : ℕ → Prop} {ys zs : List ι} {a b : ι}


theorem Data.members (D : Data ι B) : D.xs.length ≤ B := D.limit.trans D.count

theorem Data.group_bound (D : Data ι B) (a : ι) : D.group a < D.n :=
  (D.group_lt a).trans_le D.many

structure Line (D : Data ι B) (ys : List ι) (m : Mem) (j : ℕ) : Prop where
  left : Code D.w (D.left ys j) (m (loc 5 j))
  right : Code D.w (D.right ys j) (m (loc 6 j))
  sum : Code D.s (D.sum ys j) (m (loc 7 j))
  bounded : m (loc 5 j) ≤ D.h ∧ m (loc 6 j) ≤ D.h

theorem Line.low (h : Line D ys m j) (hi : i < 128) (x : ℕ) :
    Line D ys (write m i x) j := by
  obtain ⟨hl,hr,hs,hb⟩ := h
  constructor <;> simp only [write_ne (by unfold loc;omega : loc 5 j ≠ i),
    write_ne (by unfold loc;omega : loc 6 j ≠ i),write_ne (by unfold loc;omega : loc 7 j ≠ i)]
    <;> assumption

theorem Line.other (h : Line D ys m j) (i x : ℕ) (hd : 8 ≤ d ∧ d < 32) :
    Line D ys (write m (loc d i) x) j := by
  obtain ⟨hl,hr,hs,hb⟩ := h
  constructor <;> simp only [write_ne (by unfold loc;omega : loc 5 j ≠ loc d i),
    write_ne (by unfold loc;omega : loc 6 j ≠ loc d i),
    write_ne (by unfold loc;omega : loc 7 j ≠ loc d i)] <;> assumption

def blank := set (addr 5 (reg 16)) (reg 9) ▷ set (addr 6 (reg 16)) (.lit 0) ▷
  set (addr 7 (reg 16)) (.lit 0)
def resetGroups := scan 16 (reg 55) blank

def clear (m : Mem) (j h : ℕ) := write (write (write m (loc 5 j) h) (loc 6 j) 0) (loc 7 j) 0

theorem blank_spec (I : Words) (h : Input D m) (hj : m 16 = j) :
    Runs B I blank m (clear m j D.h) 3 := by
  have hh := (at_loc (register (B := B) (I := I) hj) 5).save (register h.horizon) D.high
  have h₁ : write m (loc 5 j) D.h 16 = j := (write_ne (by unfold loc;omega) _ _).trans hj
  have h₂ : write (write m (loc 5 j) D.h) (loc 6 j) 0 16 = j :=
    (write_ne (by unfold loc;omega) _ _).trans h₁
  have hr := hh.seq (((at_loc (register h₁) 6).save (lit 0) (Nat.zero_le B)).seq
    ((at_loc (register h₂) 7).save (lit 0) (Nat.zero_le B)))
  exact hr

theorem clear_eq (m : Mem) (D : Data ι B) (j : ℕ) : Line D [] (clear m j D.h) j := by
  have := D.time
  constructor
  · rw [clear,write_ne (by unfold loc;omega),write_ne (by unfold loc;omega),write_eq]
    change Code D.w ((D.h:ℚ)/D.w) D.h
    unfold Code
    field_simp
  · rw [clear,write_ne (by unfold loc;omega),write_eq]
    exact Code.zero _
  · rw [clear,write_eq]
    exact Code.zero _
  · unfold clear
    rw [write_ne (by unfold loc;omega : loc 5 j ≠ _),
      write_ne (by unfold loc;omega : loc 5 j ≠ _),write_eq,
      write_ne (by unfold loc;omega),write_eq]
    exact ⟨le_rfl,Nat.zero_le _⟩

theorem clear_preserves (h : Line D [] m i) (hi : i < j) : Line D [] (clear m j D.h) i := by
  have he (d : ℕ) (hd : d < 32) : clear m j D.h (loc d i) = m (loc d i) := by
    rw [clear,write_ne (by unfold loc;omega),write_ne (by unfold loc;omega),
      write_ne (by unfold loc;omega)]
  obtain ⟨hl,hr,hs,hb⟩ := h
  constructor <;> simp only [he 5 (by decide),he 6 (by decide),he 7 (by decide)] <;> assumption

theorem resetGroups_spec (I : Words) (h : Input D m) :
    ∃ t, Runs B I resetGroups m t (1+(D.k*5+1)) ∧ Frame D m t ∧
      ∀ j < D.k, Line D [] t j := by
  let R (j : ℕ) (t : Mem) := t 16 = j ∧ Frame D m t ∧ ∀ i < j, Line D [] t i
  have init : R 0 (write m 16 0) :=
    ⟨write_eq ..,Frame.tick (Area.refl _ _) _ (by decide),by simp⟩
  have step (j) (hj : j < D.k) (t) (ht : R j t) :
      ∃ v, Runs B I blank t v 3 ∧ v 16 = j ∧ R (j+1) (write v 16 (j+1)) := by
    have hl := hj.trans_le D.many
    have hf := ((ht.2.1.store D.h (by decide : 5 ≤ 5 ∧ 5 ≤ 14) hl).store 0
      (by decide : 5 ≤ 6 ∧ 6 ≤ 14) hl).store 0 (by decide : 5 ≤ 7 ∧ 7 ≤ 14) hl
    refine ⟨_,blank_spec I (h.preserve ht.2.1) ht.1,?_,write_eq ..,hf.tick _ (by decide),?_⟩
    · rw [clear,write_ne (by unfold loc;omega),write_ne (by unfold loc;omega),
        write_ne (by unfold loc;omega),ht.1]
    · intro i hi
      apply Line.low _ (by decide)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hl|rfl
      · exact clear_preserves (ht.2.2 i hl) hl
      · exact clear_eq ..
  obtain ⟨t,ht,_,hf,hs⟩ := scanning (b := reg 55) R
    (fun _ _ _ ht => ⟨ht.1,register (h.preserve ht.2.1).count⟩) (D.many.trans D.count) step init
  exact ⟨t,ht,hf,hs⟩

end DSA.RAM.Grouping.Catalogue
