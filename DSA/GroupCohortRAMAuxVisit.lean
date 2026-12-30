/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxPublish

@[expose] public section

namespace DSA.RAM.Grouping.AuxCatalogue
open Exact Exact.Term
open scoped DSA.RAM.Block
open Box Box.Auxiliary

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v d x y l : ℕ} {xs ys zs : List ι} {b c : ι} {P Q : ℕ → Prop}

variable {p : D.Group} {ps : List D.Group} {a : ι} {z : ℚ} {q rate : ℕ} {cmd : Cmd}


structure Session (B q : ℕ) (m : Mem) : Prop where
  small : Small B m
  fresh : Fresh B m
  param : m 64 = q
  budget : m 65 = B

theorem Session.next (h : Session B q m) (hv : Exact.Valid B I) (hr : Runs B I cmd m t k)
    (hf : Area (work D) m t) : Session B q t :=
  ⟨remains_small hr hv h.small,h.fresh.keep hf,
    (hf _ (work.reg D (by decide) (by decide) (by decide))).trans h.param,
    (hf _ (work.reg D (by decide) (by decide) (by decide))).trans h.budget⟩

theorem Tape.drop (h : Tape D m i (xs++ys)) : Tape D m (i+xs.length) ys := by
  refine ⟨h.data,h.len,by have := h.rest;rw [List.length_append] at this;omega,?_,?_⟩
  · intro j hj
    have hh := h.labels (xs.length+j) (by simp [hj])
    rw [List.getElem_append_right (by omega)] at hh
    simpa only [Nat.add_sub_cancel_left,Nat.add_assoc] using hh
  · intro j hj
    have hh := h.rows (xs.length+j) (by simp [hj])
    rw [List.getElem_append_right (by omega)] at hh
    simpa only [Nat.add_sub_cancel_left,Nat.add_assoc] using hh

structure Done (D : Data ι B) (m : Mem) (C : D.Box) (x : ℕ) : Prop where
  record : Record D m C x
  placed : Placed D m C

def prep := (init ▷ consume) ▷ publish
def visit (cmd : Cmd) := prep ▷ cmd

theorem prep_run (I : Words) (hv : Exact.Valid B I) (hm : Small B m)
    (h : Tape D m i (p.members++zs)) (f : Route D p x zs)
    (hc : m 11 = i) (hx : m 5 = x) :
    ∃ t, Runs B I prep m t (6+(p.members.length*10+1)+4) ∧
      Patch D p.members x m t ∧ ReadyBox D t p x i := by
  have hn := p.ne
  obtain ⟨a,us,ha⟩ := List.exists_cons_of_ne_nil hn
  obtain ⟨t,hr,hf,hg⟩ := read_run I h f ha hc hx
  obtain ⟨u,hu,hu',hw⟩ := publish_run I (h.preserve hf f.lower).data
    (remains_small hr hv hm) f.upper hg ha
  exact ⟨_,hr.seq hu,Area.trans hf hu',hw⟩

theorem visit_run (hs : Serves D I q rate cmd) (hv : Exact.Valid B I) (hm : Session B q m)
    (h : Tape D m i (p.members++zs)) (f : Route D p x zs)
    (hc : m 11 = i) (hx : m 5 = x) :
    ∃ t, Runs B I (visit cmd) m t (6+(p.members.length*10+1)+4+rate*p.members.length) ∧
      Patch D p.members x m t ∧ t 5 = x+1 ∧ t 11 = i+p.members.length ∧ Done D t p.label x := by
  obtain ⟨t,hr,hf,hg⟩ := prep_run I hv hm.small h f hc hx
  have ht := h.preserve hf f.lower
  have hu := hm.next hv hr (hf.main f.lower (fun _ hb => in_S p hb))
  have hl := h.rest
  rw [List.length_append] at hl
  obtain ⟨u,hw,hw',hp⟩ := hs p t i ht.data hu.small hu.fresh hu.param hu.budget
    (by omega) hg.lo hg.len ht.left
  exact ⟨_,hr.seq hw,Area.trans hf (footprint.patch hw' _),
    (hw' _ (footprint.reg _ _ (by decide))).trans hg.count,
    (hw' _ (footprint.reg _ _ (by decide))).trans hg.cursor,hg.record.safe hw' f.upper,hp⟩

theorem Done.keep {C : D.Box} (h : Done D m C i) (g : Patch D ys (i+1) m t) (hi : i < D.n)
    (hd : ∀ b ∈ C.val, b ∉ ys) : Done D t C i :=
  ⟨h.record.keep g hi hd,h.placed.keep g hd⟩

end DSA.RAM.Grouping.AuxCatalogue
