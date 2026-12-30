/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxConsume
public import DSA.GroupDuplicate

@[expose] public section

namespace DSA.RAM.Grouping.AuxCatalogue
open Exact Exact.Term
open scoped DSA.RAM.Block
open Box Box.Auxiliary

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v d x y l : ℕ} {xs ys zs : List ι} {b c : ι} {P Q : ℕ → Prop}

variable {p : D.Group} {ps : List D.Group} {a : ι} {z : ℚ} {q rate : ℕ} {cmd : Cmd}


structure ReadyBox (D : Data ι B) (t : Mem) (p : D.Group) (x i : ℕ) : Prop where
  count : t 5 = x+1
  cursor : t 11 = i + p.members.length
  lo : t 16 = i
  len : t 17 = p.members.length
  record : Record D t p.label x

def publish := set (addr 12 (reg 5)) (reg 13) ▷ set (addr 13 (reg 5)) (reg 14) ▷
  set (addr 14 (reg 5)) (reg 0) ▷ inc 5

theorem publish_run (I : Words) (h : Fields D m) (hm : Small B m) (hx : x < D.n)
    (g : Running D m a x i p.members) (ha : p.members = a :: ys) :
    ∃ t, Runs B I publish m t 4 ∧ Patch D p.members x m t ∧ ReadyBox D t p x i := by
  have he : Patch D p.members x m m := Area.refl _ _
  have h₁ := (at_loc (register (B:=B) (I:=I) g.number) 12).save (register (i:=13) rfl) (hm 13)
  let t₁ := write m (loc 12 x) (m 13)
  have g₁ : Patch D p.members x m t₁ := he.record _ (by decide) hx
  have h₁' (j) (hj : j < 128) : t₁ j = m j := write_ne (by unfold loc;omega) _ _
  have h₂ := (at_loc (register (B:=B) (I:=I) ((h₁' 5 (by decide)).trans g.number)) 13).save
    (register (h₁' 14 (by decide))) (hm 14)
  let t₂ := write t₁ (loc 13 x) (m 14)
  have g₂ : Patch D p.members x m t₂ := g₁.record _ (by decide) hx
  have h₂' (j) (hj : j < 128) : t₂ j = m j :=
    (write_ne (by unfold loc;omega) _ _).trans (h₁' _ hj)
  have h₃ := (at_loc (register (B:=B) (I:=I) ((h₂' 5 (by decide)).trans g.number)) 14).save
    (register (h₂' 0 (by decide))) h.cap_le
  let t₃ := write t₂ (loc 14 x) (m 0)
  have g₃ : Patch D p.members x m t₃ := g₂.record _ (by decide) hx
  have h₃' (j) (hj : j < 128) : t₃ j = m j :=
    (write_ne (by unfold loc;omega) _ _).trans (h₂' _ hj)
  have h₄ := bump (B:=B) (I:=I) ((h₃' 5 (by decide)).trans g.number) (hx.trans_le D.size)
  let t₄ := write t₃ 5 (x+1)
  have g₄ : Patch D p.members x m t₄ := Area.set g₃ _ (.inl rfl)
  have h₄' (j) (hj : j < 128) (hne : j ≠ 5) : t₄ j = m j :=
    (write_ne hne _ _).trans (h₃' _ hj)
  have rr := h₁.seq (h₂.seq (h₃.seq h₄))
  refine ⟨_,rr,g₄,write_eq ..,(h₄' _ (by decide) (by decide)).trans g.cursor,
    (h₄' _ (by decide) (by decide)).trans g.lo,(h₄' _ (by decide) (by decide)).trans g.count,
    ?_,?_,?_,?_⟩
  · change Code D.w ((onHulls D.X).start p.label.val.toList) (t₄ (loc 12 x))
    unfold t₄ t₃ t₂ t₁
    rw [Packet.left ha,write_ne (by unfold loc;omega),write_ne (by unfold loc;omega),
      write_ne (by unfold loc;omega),write_eq]
    exact g.start
  · obtain ⟨z,hz,hv⟩ := g.stop
    change Code D.w ((onHulls D.X).stop p.label.val.toList) (t₄ (loc 13 x))
    unfold t₄ t₃ t₂
    rw [Packet.right hz (by simp [ha]),write_ne (by unfold loc;omega),
      write_ne (by unfold loc;omega),write_eq]
    exact hv
  · change Code D.s (D.τ^18) (t₄ (loc 14 x))
    unfold t₄ t₃
    rw [write_ne (by unfold loc;omega),write_eq]
    exact h.cap
  · intro j hj
    change t₄ (loc 9 (D.tag j)) = x
    unfold t₄ t₃ t₂ t₁
    rw [write_ne (by unfold loc;omega),write_ne (by unfold loc;omega),
      write_ne (by unfold loc;omega),write_ne (by unfold loc;omega)]
    exact g.hosts _ (p.mem.mpr hj)

variable {C : D.Box}

theorem footprint.reg (D : Data ι B) (C : D.Box) (hj : j < 20) : ¬footprint D C j := by
  have := D.low_addr
  rintro (e|e|⟨d,b,_,_,rfl⟩) <;> (try unfold side at *) <;> (try unfold loc at *) <;> omega

theorem footprint.col (D : Data ι B) (C : D.Box) (hd : d < 32)
    (he : d < 10 ∨ 11 < d) (hi : i < D.n) : ¬footprint D C (loc d i) := by
  have := D.before hd hi
  rintro (e|e|⟨d,b,_,_,h⟩) <;> (try unfold side at *) <;> unfold loc at * <;> omega

theorem footprint.patch (h : Area (footprint D p.label) m t) (x : ℕ) : Patch D p.members x m t := by
  apply Area.mono h
  rintro j (e|e|⟨d,b,hd,hb,rfl⟩)
  · exact .inr (.inr (.inl e))
  · exact .inr (.inr (.inr (.inl e)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨_,_,by omega,by omega,p.mem.mpr hb,rfl⟩))))

theorem Record.safe (h : Record D m C x) (g : Area (footprint D C) m t)
    (hx : x < D.n) : Record D t C x := by
  constructor
  · rw [g _ (footprint.col _ _ (by decide) (by decide) hx)];exact h.start
  · rw [g _ (footprint.col _ _ (by decide) (by decide) hx)];exact h.stop
  · rw [g _ (footprint.col _ _ (by decide) (by decide) hx)];exact h.height
  · intro i hi
    rw [g _ (footprint.col _ _ (by decide) (by decide) (D.tags i)),h.host i hi]

end DSA.RAM.Grouping.AuxCatalogue
