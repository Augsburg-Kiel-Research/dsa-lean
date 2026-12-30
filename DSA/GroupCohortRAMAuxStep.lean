/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxInit

@[expose] public section

namespace DSA.RAM.Grouping.AuxCatalogue
open Exact Exact.Term
open scoped DSA.RAM.Block
open Box Box.Auxiliary

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v d x y l : ℕ} {xs ys zs : List ι} {b c : ι} {P Q : ℕ → Prop}

variable {p : D.Group} {ps : List D.Group} {a : ι} {z : ℚ} {q rate : ℕ} {cmd : Cmd}


def widen := branch .less (reg 14) right
  (set (.lit 14) right) (set (.lit 14) (reg 14))
def advance := widen ▷ set (addr 9 car) (reg 5) ▷ inc 11 ▷ inc 17

def endTime (D : Data ι B) (m : Mem) (b : ι) :=
  max (m 14) (m (loc 4 (D.tag b)))

theorem widen_run (I : Words) (h : Tape D m (i+xs.length) (b :: ys))
    (g : Running D m a x i xs) :
    Runs B I widen m (write m 14 (endTime D m b)) 2 := by
  have hh := h.future (I:=I) g.cursor
  have hr := register (i:=14) (B:=B) (I:=I) (m:=m) rfl
  have ht := hr.lt hh
  by_cases e : m 14 < m (loc 4 (D.tag b))
  · have hu := ht.use (d:=set (.lit 14) (reg 14)) e
      (hh.assign 14 ((h.data.ends _).trans D.max_time))
    rw [endTime,max_eq_right e.le]
    exact hu
  · obtain ⟨z,hz,hv⟩ := g.stop
    obtain ⟨c,_,rfl⟩ := hz.mem
    have hu := ht.miss (c:=set (.lit 14) right) e
      (hr.assign 14 ((hv.unique (h.data.stop c)).le.trans ((h.data.ends c).trans D.max_time)))
    rw [endTime,max_eq_left (le_of_not_gt e)]
    exact hu

theorem advance_run (I : Words) (h : Tape D m (i+xs.length) (b :: ys))
    (g : Running D m a x i xs) (hb : b ∈ p.members) (hx : x < D.n) :
    ∃ t, Runs B I advance m t 5 ∧ Patch D p.members x m t ∧
      Running D t a x i (xs++[b]) := by
  have h₁ := widen_run I h g
  let t₁ := write m 14 (endTime D m b)
  have he : Patch D p.members x m m := Area.refl _ _
  have g₁ : Patch D p.members x m t₁ := he.scratch _ (by decide)
  have hu : Tape D t₁ (i+xs.length) (b :: ys) := h.tick _ (by decide)
  have hc : t₁ 11 = i+xs.length := by simp [t₁,write,g.cursor]
  have hc' : t₁ 5 = x := by simp [t₁,write,g.number]
  have h₂ := (at_loc (hu.car (I:=I) hc) 9).save (register hc') (hx.le.trans D.size)
  let t₂ := write t₁ (loc 9 (D.tag b)) x
  have g₂ : Patch D p.members x m t₂ := g₁.host hb
  have hu₂ : t₂ 11 = i+xs.length := (write_ne (by unfold loc;omega) _ _).trans hc
  have h₃ := bump (B:=B) (I:=I) hu₂ (h.lt.trans_le D.count)
  let t₃ := write t₂ 11 (i+xs.length+1)
  have g₃ : Patch D p.members x m t₃ := g₂.scratch _ (by decide)
  have hu₃ : t₃ 17 = xs.length := by
    unfold t₃ t₂ t₁
    rw [write_ne (by decide),write_ne (by unfold loc;omega),write_ne (by decide),g.count]
  have h₄ := bump (B:=B) (I:=I) hu₃ (by have := h.lt;have := D.count;omega)
  let t₄ := write t₃ 17 (xs.length+1)
  have g₄ : Patch D p.members x m t₄ := g₃.scratch _ (by decide)
  have rr := h₁.seq (h₂.seq (h₃.seq h₄))
  have hg (j : ℕ) (hj : j = 5 ∨ j = 12 ∨ j = 13 ∨ j = 16) : t₄ j = m j := by
    unfold t₄ t₃ t₂ t₁
    rw [write_ne (by omega),write_ne (by omega),write_ne (by unfold loc;omega),
      write_ne (by omega)]
  refine ⟨t₄,rr,g₄,hg _ (by decide) |>.trans g.number,?_,hg _ (by decide) |>.trans g.row,?_,?_,
    hg _ (by decide) |>.trans g.lo,?_,?_⟩
  · simp [t₄,t₃,write,Nat.add_assoc]
  · rw [hg _ (by decide)];exact g.start
  · obtain ⟨z,hz,hv⟩ := g.stop
    refine ⟨_,hz.push b,?_⟩
    unfold t₄ t₃ t₂ t₁
    rw [write_ne (by decide),write_ne (by decide),write_ne (by unfold loc;omega),write_eq]
    exact Catalogue.code_max hv (h.data.stop _) D.unit
  · simp [t₄,write]
  · intro j hj
    unfold t₄ t₃ t₂ t₁
    rw [write_ne (by unfold loc;omega),write_ne (by unfold loc;omega)]
    by_cases hj' : j = b
    · subst j;rw [write_eq]
    · have hne := D.tag.injective.ne hj'
      rw [write_ne (by unfold loc;omega),write_ne (by unfold loc;omega)]
      exact g.hosts _ ((List.mem_append.mp hj).resolve_right (fun he => hj' (List.mem_singleton.mp he)))

end DSA.RAM.Grouping.AuxCatalogue
