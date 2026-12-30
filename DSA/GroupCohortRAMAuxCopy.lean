/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxSort
public import DSA.GroupCohortRAMAuxInterface

@[expose] public section

namespace DSA.RAM.Grouping.AuxCatalogue
open Exact Exact.Term
open scoped DSA.RAM.Block
open Box Box.Auxiliary

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v d x y l : ℕ} {xs ys zs : List ι} {b c : ι} {P Q : ℕ → Prop}


def copy := set (addr 15 (reg 11)) (Cohort.row 27 (slot (reg 11))) ▷
  set (addr 18 (reg 11)) (Cohort.row 28 (slot (reg 11)))

def copied (D : Data ι B) (t : Mem) (i : ℕ) (b : ι) :=
  write (write t (loc 15 i) (D.tag b)) (loc 18 i) (D.r b)

set_option maxRecDepth 4096 in
theorem copy_run (I : Words) (h : Input D t) (hs : Sorted D t ys)
    (hi : i < ys.length) (hj : i < D.n) (he : t 11 = i) :
    Runs B I copy t (copied D t i ys[i]) 2 ∧ SortFrame D t (copied D t i ys[i]) := by
  obtain ⟨j,hj',hg,hk⟩ := hs _ hi
  have ht := (((register (B:=B) (I:=I) h.base).add (register h.length)).add (register he)).get hg
  have hu := (at_loc ht 27).get ((h.labels _ hj').trans (congrArg D.tag hk.symm))
  have hr := (at_loc (register he) 15).save hu ((D.tags _).le.trans D.size)
  let v := write t (loc 15 i) (D.tag ys[i])
  have hf : SortFrame D t v := Area.set (Area.refl _ _) _ (.inr (.inr (.inr
    ⟨_,_,.inl rfl,hj,rfl⟩)))
  have he' : v 11 = i := (write_ne (by unfold loc;omega) _ _).trans he
  have g := h.keep hf
  have hh : v (D.a+D.xs.length+i) = j :=
    (write_ne (by have := D.before (by decide : 15 < 32) hj;omega) _ _).trans hg
  have ht' := (((register (B:=B) (I:=I) g.base).add (register g.length)).add (register he')).get hh
  have hv := (at_loc ht' 28).get (g.values _ hj')
  have hw := (at_loc (register he') 18).save (hv.eq (congrArg D.r hk.symm))
    ((by rw [hk];exact D.legal hj' : D.r ys[i] ≤ D.R).trans ((Nat.le_succ _).trans D.cap))
  have h₂ := hr.seq hw
  exact ⟨h₂,Area.set hf _ (.inr (.inr (.inr ⟨_,_,.inr rfl,hj,rfl⟩)))⟩

def Rows (D : Data ι B) (m : Mem) (i : ℕ) (xs : List ι) :=
  ∀ j (hj : j < xs.length), m (loc 18 (i+j)) = D.r xs[j]

theorem copy_all (I : Words) (h : Input D m) (hs : Sorted D m ys) (hp : ys.Perm D.xs) :
    ∃ t, Runs B I (scan 11 (reg 54) copy) m t (1+(D.xs.length*4+1)) ∧
      SortFrame D m t ∧ Slice D t 0 ys ∧ Rows D t 0 ys := by
  have ha := D.low_addr
  have hn := D.len
  have hl := hp.length_eq
  let R (j : ℕ) (t : Mem) := SortFrame D m t ∧ t 11 = j ∧ Sorted D t ys ∧
    ∀ i (hi : i < ys.length), i < j →
      t (loc 15 i) = D.tag ys[i] ∧ t (loc 18 i) = D.r ys[i]
  have hi : R 0 (write m 11 0) :=
    ⟨SortFrame.tick (D := D) (Area.refl _ _) _,write_eq ..,hs.write (by omega) _,
      fun _ _ h => by omega⟩
  have step (j) (hj : j < D.xs.length) (u : Mem) (hu : R j u) :
      ∃ v, Runs B I copy u v 2 ∧ v 11 = j ∧ R (j+1) (write v 11 (j+1)) := by
    have hj' : j < ys.length := hj.trans_eq hl.symm
    obtain ⟨hr,hf⟩ := copy_run I (h.keep hu.1) hu.2.2.1 hj' (hj.trans_le hn) hu.2.1
    have hh := ((hu.2.2.1.write (D.before (by decide : 15 < 32) (hj.trans_le hn))
      (D.tag ys[j])).write (D.before (by decide : 18 < 32) (hj.trans_le hn)) (D.r ys[j]))
    refine ⟨_,hr,?_,SortFrame.tick (D:=D) (Area.trans hu.1 hf) _,write_eq ..,
      hh.write (by omega) _,?_⟩
    · rw [copied,write_ne (by unfold loc;omega),write_ne (by unfold loc;omega),hu.2.1]
    intro i hi hij
    rw [write_ne (by unfold loc;omega),write_ne (by unfold loc;omega),copied]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hh|rfl
    · rw [write_ne (by unfold loc;omega),write_ne (by unfold loc;omega),
        write_ne (by unfold loc;omega),write_ne (by unfold loc;omega)]
      exact hu.2.2.2 i hi hh
    · rw [write_ne (by unfold loc;omega),write_eq,write_eq]
      exact ⟨rfl,rfl⟩
  obtain ⟨u,hu,hu',_,_,he⟩ := scanning (i := 11) (b := reg 54) R
    (fun _ _ _ hg => ⟨hg.2.1,register (h.keep hg.1).length⟩) D.count step hi
  exact ⟨_,hu,hu',fun i hi => by rw [zero_add];exact (he i hi (hi.trans_eq hl)).1,
    fun i hi => by rw [zero_add];exact (he i hi (hi.trans_eq hl)).2⟩

end DSA.RAM.Grouping.AuxCatalogue
