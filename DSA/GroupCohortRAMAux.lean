/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxLoop

@[expose] public section

namespace DSA.RAM.Grouping.AuxCatalogue
open Exact Exact.Term
open scoped DSA.RAM.Block
open Box Box.Auxiliary


/-!
# Auxiliary catalogue on the exact RAM

Sort once by the lexicographic key consisting of the assigned row
and the encoded start. Scan to the end of each component, maintaining
its hull and setting its host identifier on every member. A command
satisfying `Serves` is invoked exactly once per nonempty component on
a consecutive slice. The fresh ordinals biject with the connected
components in `Box.Auxiliary`.
-/
variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v d x y l : ℕ} {xs ys zs : List ι} {b c : ι} {P Q : ℕ → Prop}

variable {p : D.Group} {ps : List D.Group} {a : ι} {z : ℚ} {q rate : ℕ} {cmd : Cmd}


def stage := sort ▷ scan 11 (reg 54) copy ▷ set (.lit 19) (reg 54) ▷ zero 11
def catalogue (cmd : Cmd) := stage ▷ deliver cmd
def staging (k R h : ℕ) := sortCost k R h + (1+(k*4+1)+2)
def cost (k R h rate : ℕ) := staging k R h + ((rate+22)*k+1)

theorem cost_bound (k R h rate : ℕ) :
    cost k R h rate ≤ (rate+100)*(k+1)*((U R h).size+1) := by
  have hh := VectorSort.cost_bound k (U R h)
  have he := Nat.le_mul_of_pos_right ((rate+84)*(k+1)) (Nat.succ_pos (U R h).size)
  unfold cost staging sortCost
  linarith

theorem stage_run (I : Words) (h : Input D m) :
    ∃ t, ∃ ps : List D.Group, Runs B I stage m t (staging D.xs.length D.R D.h) ∧
      Area (work D) m t ∧ Tape D t 0 (ps.flatMap Packet.members) ∧ t 11 = 0 ∧ t 5 = D.off ∧
      (ps.flatMap Packet.members).Perm D.xs ∧
      (ps.flatMap Packet.members).Pairwise (Earlier D.X D.r) := by
  obtain ⟨u,ys,hu,hu',hs,hp,ho⟩ := sort_run I h
  obtain ⟨v,hv,hv',hl,hr⟩ := copy_all I (h.keep hu') hs hp
  have hg := h.keep (Area.trans hu' hv')
  have hf := (register (B:=B) (I:=I) hg.length).assign 19 D.count
  let t := write v 19 D.xs.length
  have hz := (lit (B:=B) (I:=I) (m:=t) 0).assign 11 (Nat.zero_le B)
  have hm : Area (work D) m t := Area.set (Area.trans hu'.main hv'.main) _
    (.inr (.inl (by decide)))
  have ht : Tape D t 0 ys := by
    refine ⟨h.toFields.keep hm,write_eq ..,by rw [zero_add,hp.length_eq],?_,?_⟩
    · intro i hi; exact (write_ne (by unfold loc;omega) _ _).trans (hl i hi)
    · intro i hi; exact (write_ne (by unfold loc;omega) _ _).trans (hr i hi)
  have hc : Closed D.X D.S D.r ys := by
    intro b hb
    exact ⟨(D.full _).mp (hp.mem_iff.mp hb),fun c hc =>
      hp.mem_iff.mpr ((D.full _).mpr (mem_component.mp hc).1)⟩
  obtain ⟨ps,he⟩ := packets ho (hp.nodup_iff.mpr D.nodup) hc
  have hh := hu.seq (hv.seq (hf.seq hz))
  have h₅ : write t 11 0 5 = D.off := by simp [t,write,hg.count]
  refine ⟨_,ps,hh,Area.set hm _ (.inr (.inl (by decide))),?_,write_eq ..,h₅,he ▸ hp,he ▸ ho⟩
  rw [he]
  exact ht.tick _ (by decide)

theorem spec (I : Words) (h : Input D m) (hi : Exact.Valid B I) (hm : Small B m)
    (hf : Fresh B m) (hq : m 64 = q) (hb : m 65 = B) (hs : Serves D I q rate cmd) :
    ∃ t, Runs B I (catalogue cmd) m t (cost D.xs.length D.R D.h rate) ∧
      Area (work D) m t ∧ ∃ e, Output D t e := by
  obtain ⟨u,ps,hu,hu',ht,hc,hx,hp,ho⟩ := stage_run I h
  have hg : Session B q m := ⟨hm,hf,hq,hb⟩
  obtain ⟨t,hr,hr',hw⟩ := deliver_run hs hi (hg.next hi hu hu') ht hc hx le_rfl
    (by rw [hp.length_eq];exact D.limit) (hp.nodup_iff.mpr D.nodup) ho
  rw [hp.length_eq] at hr
  exact ⟨_,hu.seq hr,Area.trans hu' (hr'.main le_rfl (fun _ hb => flat_S ps hb)),hw.output hp⟩

end DSA.RAM.Grouping.AuxCatalogue
