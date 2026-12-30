/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMLast

@[expose] public section

namespace DSA.RAM.Grouping.Cohort
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v r d x : ℕ} {P Q : ℕ → Prop} {ys zs : List ι} {f : ι → ℕ}


variable [DecidableEq ι]

def back := reg 13 - E.lit 1 - reg 16
def revKey := E.get (reg 96 + atSlot back) + E.lit 1
def choose := branch .equal (reg 18) revKey Block.skip (set (.lit 19) (atSlot back + E.lit 1))
def assignMark := choose ▷ set (.lit 18) revKey ▷ set (addr 11 (sorted back)) (reg 19)
def markList := byKey (fillKey number) ▷ zero 18 ▷ scan 16 (reg 13) assignMark
def markCost (k cap : ℕ) := sortCost k cap + (1+(1+(k*6+1)))

structure Desc (D : Data ι B) (m : Mem) (ys zs : List ι) (t : Mem) : Prop where
  frame : Frame D (· = 11) m t
  order : InOrder D t ys
  keys : Stored D (key D) t
  cursor : t 16 = zs.length
  seen : Seen D zs (t 18) (t 19)
  output : ∀ i ∈ zs, t (loc 11 (D.tag i)) = mark D i

structure Window (D : Data ι B) (ys zs : List ι) (t : Mem) (i : ι) : Prop where
  input : Input D t
  order : InOrder D t ys
  keys : Stored D (key D) t
  cursor : t 16 = zs.length
  perm : ys.Perm D.xs
  active : ∃ ws, ys.reverse = zs ++ i::ws

variable {a : ι}

theorem Window.write (h : Window D ys zs t a) (hv : v = 18 ∨ v = 19) (x : ℕ) :
    Window D ys zs (Exact.write t v x) a := by
  have := D.space
  have hf := (Frame.refl D Empty t).low x (i := v) (by omega)
  exact ⟨h.input.safe hf,h.order.write (by omega) _,h.keys.write (by omega) _,
    (write_ne (by omega) _ _).trans h.cursor,h.perm,h.active⟩

theorem Window.read (h : Window D ys zs t a) (I : Words) :
    Term B I t (atSlot back) (D.pos a) ∧ Term B I t revKey (key D a + 1) ∧
      Term B I t (sorted back) (D.tag a) := by
  obtain ⟨ws,he⟩ := h.active
  obtain ⟨hj,hj'⟩ := point he
  rw [List.getElem_reverse] at hj'
  rw [List.length_reverse] at hj
  have hx := h.input.count.trans h.perm.length_eq.symm
  have ht := ((register (B := B) (I := I) hx).sub (lit 1) (by omega)).sub
    (register h.cursor) (by omega)
  have hl : ys.length - 1 - zs.length < ys.length := by omega
  have ha := (h.order.atSlot h.input ht hl).eq (congrArg D.pos hj')
  have hi := h.perm.mem_iff.mp (List.mem_of_getElem hj')
  exact ⟨ha,(((register h.input.base).add ha).get (h.keys _ hi)).add (lit 1),
    (h.order.select h.input h.perm ht hl).eq (congrArg D.tag hj')⟩

theorem Window.choose (h : Window D ys zs t a) (I : Words)
    (hi : a ∈ D.xs) (he : (if t 18 = key D a + 1 then t 19 else D.pos a + 1) = mark D a) :
    ∃ u, Runs B I Cohort.choose t u 2 ∧ Frame D Empty t u ∧ Window D ys zs u a ∧
      u 19 = mark D a := by
  obtain ⟨hi',hk,_⟩ := h.read I
  have ht := (register (i := 18) rfl).equal hk
  by_cases hh : t 18 = key D a + 1
  · rw [ite_eq_left hh] at he
    have hc := ht.use (d := set (.lit 19) (atSlot back + E.lit 1)) hh
      ((Runs.skip _ _ _).weaken (by decide : 0 ≤ 1))
    exact ⟨t,hc,Frame.refl _ _ _,h,he⟩
  · rw [ite_eq_right hh] at he
    have hc := ht.miss (c := Block.skip) hh
      ((hi'.add (lit 1)).assign 19 ((D.pos_lt hi).trans_le D.len))
    exact ⟨_,hc,(Frame.refl D Empty t).low _ (by decide),h.write (.inr rfl) _,
      (write_eq ..).trans he⟩

theorem key_lt (g : Grid D m) {a : ι} (hi : a ∈ D.xs) : key D a + 1 ≤ B := by
  have := (radix_le g hi).trans_le D.bound
  unfold key mask
  split <;> omega

set_option maxRecDepth 8192 in
theorem Desc.step {ws : List ι} (h : Desc D m ys zs t) (I : Words)
    (g : Grid D m) (hp : ys.Perm D.xs) (hs : ys.Pairwise (By D (key D)))
    (he : ys.reverse = zs ++ a::ws) :
    ∃ v, Runs B I assignMark t v 4 ∧ v 16 = zs.length ∧
      Desc D m ys (zs++[a]) (write v 16 (zs.length+1)) := by
  have hr := ys.reverse_perm.trans hp
  have hi : a ∈ D.xs := hr.mem_iff.mp (by simp [he])
  have ha := D.space
  have hx := D.loc_lt (by decide : 11 < 32) (D.tag_lt _ hi)
  have hw : Window D ys zs t a := ⟨g.input.preserve h.frame (by decide),
    h.order,h.keys,h.cursor,hp,_,he⟩
  obtain ⟨hh,hv⟩ := h.seen.step hr (List.pairwise_reverse.mpr hs) he
  obtain ⟨u,h₁,hf,hu,hu'⟩ := hw.choose I hi hv
  have h₂ := (hu.read I).2.1.assign 18 (key_lt g hi)
  have hv := hu.write (.inl rfl) (key D a + 1)
  have h₃ := (at_loc (hv.read I).2.2 11).save
    (register ((write_ne (by decide) _ _).trans hu')) ((mark_le hi).trans D.len)
  have hg := ((h.frame.trans (hf.any _)).low (key D a + 1) (i := 18) (by decide)).table
    (mark D a) (by decide : 11 < 32) rfl (D.tag_lt _ hi)
  have hc := h₁.seq (h₂.seq h₃)
  refine ⟨_,hc,(write_ne (by unfold loc;omega) _ _).trans hv.cursor,hg.low _ (by decide),
    (hv.order.write hx _).write (by omega) _,(hv.keys.write hx _).write (by omega) _,?_,?_,?_⟩
  · simp [write_eq]
  · rw [write_ne (by decide),write_ne (by unfold loc;omega),write_eq,
      write_ne (by decide),write_ne (by unfold loc;omega),write_ne (by decide),hu']
    exact hh
  · intro j hj
    rw [write_ne (by unfold loc;omega)]
    rcases List.mem_append.mp hj with hj|hj
    · have hne : D.tag j ≠ D.tag a := D.tag.injective.ne (by
        intro e
        have hn := hr.nodup_iff.mpr D.nodup
        rw [he] at hn
        exact (List.nodup_append.mp hn).2.2 _ hj a List.mem_cons_self e)
      have hj' : j ∈ D.xs := hr.mem_iff.mp (by simp [he,hj])
      rw [write_ne (by unfold loc;omega),write_ne (by unfold loc;omega),
        hf.col (by decide) id (D.tag_lt _ hj'),h.output _ hj]
    · rw [List.mem_singleton.mp hj,write_eq]

theorem markList_spec (I : Words) (g : Grid D m) :
    ∃ t, Runs B I markList m t (markCost D.xs.length D.cap) ∧ Frame D (· = 11) m t ∧
      (∀ i ∈ D.xs, t (loc 11 (D.tag i)) = mark D i) := by
  obtain ⟨u,ys,hu,hf,hk,ho,hp,hs⟩ := sortGrid_spec I g
  have ha := D.space
  have hi : Desc D m ys [] (write (write u 18 0) 16 0) :=
    ⟨((hf.any _).low _ (by decide)).low _ (by decide),
      (ho.write (by omega) _).write (by omega) _,(hk.write (by omega) _).write (by omega) _,
      write_eq ..,⟨by simp,.inl ⟨(write_ne (by decide) _ _).trans (write_eq ..),rfl⟩⟩,by simp⟩
  have hr := ys.reverse_perm.trans hp
  obtain ⟨t,ht,he⟩ := scanningList (Desc D m ys) (hr.length_eq.le.trans D.len)
    (fun _ _ _ h => ⟨h.cursor,(g.input.preserve h.frame (by decide)).count.trans hr.length_eq.symm⟩)
    (fun _ _ _ ha _ h => h.step I g hp hs ha) hi
  rw [hr.length_eq] at ht
  exact ⟨t,hu.seq (((lit 0).assign 18 (Nat.zero_le B)).seq ht),he.frame,
    fun i hx => he.output _ (hr.mem_iff.mpr hx)⟩


end DSA.RAM.Grouping.Cohort
