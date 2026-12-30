/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxVisit

@[expose] public section

namespace DSA.RAM.Grouping.AuxCatalogue
open Exact Exact.Term
open scoped DSA.RAM.Block
open Box Box.Auxiliary

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v d x y l : ℕ} {xs ys zs : List ι} {b c : ι} {P Q : ℕ → Prop}

variable {p : D.Group} {ps : List D.Group} {a : ι} {z : ℚ} {q rate : ℕ} {cmd : Cmd}


structure Written (D : Data ι B) (t : Mem) (x : ℕ) (ps : List D.Group) : Prop where
  count : t 5 = x+ps.length
  records : ∀ j (hj : j < ps.length), Done D t ps[j].label (x+j)

theorem Written.append (h : Written D t (x+1) ps) (g : Done D t p.label x) :
    Written D t x (p :: ps) := by
  refine ⟨by rw [h.count,List.length_cons];omega,?_⟩
  intro j hj
  cases j with
  | zero => exact g
  | succ j =>
    rw [List.getElem_cons_succ,show x+j.succ = x+1+j by omega]
    exact h.records _ (by simpa using hj)

def deliver (cmd : Cmd) := loop (reg 11) (reg 19) (visit cmd)

theorem deliver_run (hs : Serves D I q rate cmd) (hv : Exact.Valid B I) (hm : Session B q m)
    (h : Tape D m i (ps.flatMap Packet.members)) (hc : m 11 = i) (hx : m 5 = x)
    (hl : D.off ≤ x) (hb : x + (ps.flatMap Packet.members).length ≤ D.n)
    (hn : (ps.flatMap Packet.members).Nodup)
    (ho : (ps.flatMap Packet.members).Pairwise (Earlier D.X D.r)) :
    ∃ t, Runs B I (deliver cmd) m t ((rate+22)*(ps.flatMap Packet.members).length+1) ∧
      Patch D (ps.flatMap Packet.members) x m t ∧ Written D t x ps := by
  induction ps generalizing m i x with
  | nil =>
    have hu := Runs.finish (B:=B) (m:=m) (I:=I) (a:=reg 11) (b:=reg 19)
      (visit cmd) trivial trivial (show m 19 ≤ m 11 by rw [h.len,hc,h.end_index])
      (by decide) (by decide)
    exact ⟨m,hu,Area.refl _ _,hx,by simp⟩
  | cons p ps ih =>
    rw [List.flatMap_cons] at h hb hn ho ⊢
    rw [List.length_append] at hb
    have hh := List.nodup_append.mp hn
    have hh' := List.pairwise_append.mp ho
    have hp := p.pos
    have hr : Route D p x (ps.flatMap Packet.members) :=
      ⟨hl,by omega,fun _ hb => flat_S ps hb,hh'.2.2,fun b hb hc => hh.2.2 b hb b hc rfl⟩
    obtain ⟨t,ht,hf,hx',hc',hd⟩ := visit_run hs hv hm h hr hc hx
    have hm' := hm.next hv ht (hf.main hr.lower (fun _ hb => in_S p hb))
    obtain ⟨u,hu,hu',hw⟩ := ih hm' (h.preserve hf hr.lower).drop hc' hx'
      (by omega) (by omega) hh.2.1 hh'.2.1
    have he : m 11 < m 19 := by
      have hh := h.rest
      rw [List.length_append] at hh
      rw [hc,h.len];omega
    have hc'' := Runs.cont (a:=reg 11) (b:=reg 19) trivial trivial he
      (by decide) (by decide) ht hu
    refine ⟨_,hc''.weaken ?_,hf.extend hu',hw.append (hd.keep hu' hr.upper
      (fun _ hb => hr.disjoint _ (p.mem.mpr hb)))⟩
    rw [List.length_append,Nat.mul_add,Nat.add_mul rate 22 p.members.length]
    omega

theorem Written.output (h : Written D t D.off ps)
    (he : (ps.flatMap Packet.members).Perm D.xs) : ∃ e, Output D t e := by
  let f (j : Fin ps.length) : D.Box := ps[j.val].label
  have hh (j : Fin ps.length) : Done D t (f j) (D.off+j.val) := h.records j.val j.isLt
  have hi : Function.Injective f := by
    intro i j hij
    have h₁ := (hh i).record.host _ (member_mem (f i))
    have h₂ := (hh j).record.host (member (f i)) (by rw [← hij]; exact member_mem _)
    exact Fin.ext (Nat.add_left_cancel (h₁.symm.trans h₂))
  have hs : Function.Surjective f := by
    intro C
    have hb := (component_of C.property (member_mem C)).1
    have hm := he.mem_iff.mpr ((D.full _).mpr hb)
    obtain ⟨p,hp,hp'⟩ := List.mem_flatMap.mp hm
    obtain ⟨j,hj,hget⟩ := List.getElem_of_mem hp
    have hc : p.label = C := Subtype.ext
      ((component_of p.label.property (p.mem.mp hp')).2.symm.trans
        (component_of C.property (member_mem C)).2)
    exact ⟨⟨j,hj⟩,(congrArg Packet.label hget).trans hc⟩
  let g := Equiv.ofBijective f ⟨hi,hs⟩
  have hc : ps.length = Fintype.card D.Box := (Fintype.card_fin _).symm.trans (Fintype.card_congr g)
  let e : D.Index := g.symm.trans (finCongr hc)
  have he' (C : D.Box) : Done D t C (D.off+(e C).val) := by
    have ha := hh (g.symm C)
    change Done D t (g (g.symm C)) _ at ha
    rw [g.apply_symm_apply] at ha
    exact ha
  exact ⟨e,by rw [h.count,hc],fun C => (he' C).record,fun C => (he' C).placed⟩

end DSA.RAM.Grouping.AuxCatalogue
