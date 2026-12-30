/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupBackup

@[expose] public section

namespace DSA.RAM.Grouping.Bridge
open Exact Exact.Term AuxCatalogue
open scoped DSA.RAM.Block

variable {B a b k l d i j y x q w : ℕ} {m n t v : Mem} {I : Words}
    {ι : Type} {D : AuxCatalogue.Data ι B} {p : D.Group} {xs : List ι}

def storeOne := set (reg 51) (.get (reg 96 + reg 51))
def putBack := branch .equal (reg 51) (.lit 51) .skip storeOne
def restore := scan 51 (.lit 256) putBack

structure Returning (m n : Mem) (a i : ℕ) (u : Mem) : Prop where
  pointer : u 96 = a
  cursor : u 51 = i
  high : ∀ j, 256 ≤ j → u j = n j
  low : ∀ j < i, j ≠ 51 → u j = m j

theorem advance (ha : 256 ≤ a) (hm : Small B m) (hp : m 96 = a)
    (h : Backed a m n) (I : Words) (hi : i < 256) (hu : Returning m n a i t) :
    ∃ v, Runs B I putBack t v 2 ∧ v 51 = i ∧ Returning m n a (i+1) (write v 51 (i+1)) := by
  have ht := (register (B := B) (I := I) hu.cursor).equal (lit 51)
  by_cases he : i = 51
  · have hb := ht.use (d := storeOne) he ((Runs.skip _ I t).weaken (by decide : 0 ≤ 1))
    refine ⟨_,hb,hu.cursor,(write_ne (by decide) ..).trans hu.pointer,write_eq ..,?_,?_⟩
    · exact fun j hj => (write_ne (by omega) ..).trans (hu.high j hj)
    · exact fun j hj hj' => (write_ne hj' ..).trans (hu.low j (by omega) hj')
  have hs : t (a+i) = m i := (hu.high _ (by omega)).trans (h i hi he)
  have hc := register (B := B) (I := I) hu.cursor
  have hw := hc.save (((register hu.pointer).add hc).get hs) (hm i)
  have hb := ht.miss (c := .skip) he hw
  refine ⟨_,hb,(write_ne (Ne.symm he) ..).trans hu.cursor,?_,write_eq ..,?_,?_⟩
  · rw [write_ne (by decide : 96 ≠ 51)]
    by_cases h96 : i = 96
    · rw [h96,write_eq,hp]
    · rw [write_ne (Ne.symm h96),hu.pointer]
  · intro j hj
    rw [write_ne (by omega : j ≠ 51),write_ne (by omega : j ≠ i)]
    exact hu.high j hj
  · intro j hj hj'
    rw [write_ne hj']
    by_cases e : j = i
    · rw [e,write_eq]
    rw [write_ne e]
    exact hu.low j (by omega) hj'

theorem restore_spec (ha : 256 ≤ a) (hm : Small B m) (hp : m 96 = a)
    (h : Backed a m n) (I : Words) (hn : n 96 = a) :
    ∃ t, Runs B I restore n t 1026 ∧ (∀ j, 256 ≤ j → t j = n j) ∧
      ∀ j < 256, j ≠ 51 → t j = m j := by
  have hi : Returning m n a 0 (write n 51 0) :=
    ⟨(write_ne (by decide) ..).trans hn,write_eq ..,fun _ _ => write_ne (by omega) ..,by simp⟩
  have hb : 256 ≤ B := ha.trans (hp ▸ hm 96)
  obtain ⟨t,ht,hu⟩ := scanning (Returning m n a) (fun _ _ _ e => ⟨e.cursor,lit 256⟩) hb
    (fun _ he _ hh => advance ha hm hp h I he hh) hi
  exact ⟨_,ht,hu.high,hu.low⟩

end DSA.RAM.Grouping.Bridge
