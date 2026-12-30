/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxStep

@[expose] public section

namespace DSA.RAM.Grouping.AuxCatalogue
open Exact Exact.Term
open scoped DSA.RAM.Block
open Box Box.Auxiliary

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v d x y l : ℕ} {xs ys zs : List ι} {b c : ι} {P Q : ℕ → Prop}

variable {p : D.Group} {ps : List D.Group} {a : ι} {z : ℚ} {q rate : ℕ} {cmd : Cmd}


structure Route (D : Data ι B) (p : D.Group) (x : ℕ) (zs : List ι) : Prop where
  lower : D.off ≤ x
  upper : x < D.n
  valid : ∀ b ∈ zs, b ∈ D.S
  later : ∀ b ∈ p.members, ∀ c ∈ zs, Earlier D.X D.r b c
  disjoint : ∀ b ∈ p.members, b ∉ zs

def flag (xs : List ι) := if xs.isEmpty then 0 else 1

def consume := loop (.lit 0) (reg 15) (advance ▷ check)

variable {us : List ι}

theorem arm (I : Words) (h : Tape D m (i+xs.length) (ys++zs))
    (g : Running D m a x i xs) (f : Route D p x zs)
    (he : p.members = xs++ys) (ha : p.members = a :: us) :
    Runs B I check m (write m 15 (flag ys)) 4 := by
  obtain ⟨z,hz,hv⟩ := g.stop
  cases ys with
  | nil =>
    simp only [List.append_nil] at he
    subst xs
    refine check_stop I h g.cursor g.row hv ?_
    intro b bs hh
    have hb : b ∈ zs := by change zs = b :: bs at hh; simp [hh]
    exact Packet.boundary (p:=p) (by simp [ha]) hz (f.valid _ hb)
      (fun hi => f.disjoint _ hi hb) (fun k hk => f.later _ hk _ hb)
  | cons b ys => exact check_more I h g.cursor g.row hv (Packet.next he ha hz)

theorem consume_run (I : Words) (h : Tape D m (i+xs.length) (ys++zs))
    (g : Running D m a x i xs) (f : Route D p x zs)
    (he : p.members = xs++ys) (ha : p.members = a :: us) (hc : m 15 = flag ys) :
    ∃ t, Runs B I consume m t (ys.length*10+1) ∧ Patch D p.members x m t ∧
      Running D t a x i p.members := by
  induction ys generalizing xs m with
  | nil =>
    simp only [List.append_nil] at he
    subst xs
    have hs := Runs.finish (B:=B) (m:=m) (I:=I) (a:=.lit 0) (b:=reg 15)
      (advance ▷ check) trivial trivial (show m 15 ≤ 0 from hc.le) (by decide) (by decide)
    exact ⟨m,hs,Area.refl _ _,g⟩
  | cons b ys ih =>
    have hb : b ∈ p.members := by simp [he]
    obtain ⟨t,hr,hf,hg⟩ := advance_run I h g hb f.upper
    have he' : p.members = (xs++[b])++ys := by simpa using he
    have ht : Tape D t (i+(xs++[b]).length) (ys++zs) := by
      rw [List.length_append,List.length_singleton,← Nat.add_assoc]
      exact h.tail.preserve hf f.lower
    have hk := arm I ht hg f he' ha
    have hnext := ht.tick (flag ys) (by decide : 11 ≤ 15 ∧ 15 ≤ 18)
    obtain ⟨u,hu,hu',hv⟩ := ih hnext (hg.keep _) he' (write_eq ..)
    have hq := Runs.cont (a:=.lit 0) (b:=reg 15) trivial trivial
      (show 0 < m 15 by simp [hc,flag]) (by decide) (by decide) (hr.seq hk) hu
    exact ⟨_,hq.weaken (by rw [List.length_cons];omega),
      Area.trans (hf.scratch _ (by decide)) hu',hv⟩

theorem read_run (I : Words) (h : Tape D m i (p.members++zs)) (f : Route D p x zs)
    (ha : p.members = a :: us) (hc : m 11 = i) (hx : m 5 = x) :
    ∃ t, Runs B I (init ▷ consume) m t (6+(p.members.length*10+1)) ∧
      Patch D p.members x m t ∧ Running D t a x i p.members := by
  have ha' : a ∈ D.S := in_S p (by simp [ha])
  have ht := h
  rw [ha,List.cons_append] at ht
  obtain ⟨t,hr,hf,hg,hc'⟩ := init_run I ht ha' hc hx p.members
  have hh : t 15 = flag p.members := by rw [ha];exact hc'
  obtain ⟨u,hu,hu',hv⟩ := consume_run (xs:=[]) (ys:=p.members) I
    (h.preserve hf f.lower) hg f (by simp) ha hh
  exact ⟨_,hr.seq hu,Area.trans hf hu',hv⟩

end DSA.RAM.Grouping.AuxCatalogue
