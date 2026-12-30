/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMOrdinaryAssign

@[expose] public section

namespace DSA.RAM.Grouping.Catalogue
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v r d x : ℕ} {P Q : ℕ → Prop} {ys zs : List ι} {a b : ι}


def finish := scan 16 (reg 56) (set (addr 10 car) (reg 8))
def edits (n j : ℕ) := j = 16 ∨ stripe 10 n j

theorem edits.reg (n : ℕ) (hi : i < 128) (he : i ≠ 16) : ¬edits n i :=
  fun h => stripe.reg hi 10 n (h.resolve_left he)

theorem edits.col (n : ℕ) (hd : d < 32) (he : d ≠ 10) (i : ℕ) : ¬edits n (loc d i) :=
  fun h => stripe.sep hd (by decide) he i n (h.resolve_left (by unfold loc;omega))

theorem edits.sub (h : edits k j) : work k j := by
  rcases h with rfl|⟨i,hi,rfl⟩
  · exact .inr (.inl (by decide))
  · exact .inr (.inr ⟨10,i,by decide,by decide,hi,rfl⟩)

theorem finish_spec (I : Words) (h : Input D m) (hs : m 8 = D.s) :
    ∃ t, Runs B I finish m t (1+(D.xs.length*3+1)) ∧ Area (edits D.n) m t ∧
      ∀ a ∈ D.xs, t (loc 10 (D.tag a)) = D.s := by
  let R (j : ℕ) (t : Mem) := t 16 = j ∧ Area (edits D.n) m t ∧
    ∀ a ∈ D.xs.take j, t (loc 10 (D.tag a)) = D.s
  have init : R 0 (write m 16 0) :=
    ⟨write_eq ..,(Area.refl _ m).set _ (.inl rfl),by simp⟩
  have step (j) (hj : j < D.xs.length) (t) (ht : R j t) :
      ∃ v, Runs B I (set (addr 10 car) (reg 8)) t v 1 ∧ v 16 = j ∧
        R (j+1) (write v 16 (j+1)) := by
    have hh := h.preserve (ht.2.1.mono fun _ => edits.sub)
    have hc : Cursor D t D.xs[j] := ⟨hh,_,hj,rfl,ht.1⟩
    have he := (ht.2.1 8 (edits.reg _ (by decide) (by decide))).trans hs
    have hv := (at_loc (I := I) hc.car 10).save (register he) D.unit
    refine ⟨_,hv,(write_ne (by unfold loc;omega) _ _).trans ht.1,write_eq ..,
      (ht.2.1.set _ (.inr ⟨_,D.small _,rfl⟩)).set _ (.inl rfl),?_⟩
    intro a ha
    rw [write_ne (by unfold loc;omega)]
    by_cases hm : a = D.xs[j]
    · rw [hm,write_eq]
    rw [List.take_succ_eq_append_getElem hj] at ha
    have hn := D.tag.injective.ne hm
    rw [write_ne (by unfold loc;omega)]
    exact ht.2.2 _ ((List.mem_append.mp ha).resolve_right (by simpa using hm))
  obtain ⟨u,hu,_,hf,hh⟩ := scanning (b := reg 56) R (fun _ _ _ ht =>
    ⟨ht.1,register ((ht.2.1 _ (edits.reg _ (by decide) (by decide))).trans h.length)⟩)
    D.members step init
  rw [List.take_length] at hh
  exact ⟨u,hu,hf,hh⟩

def catalogue := markAll ▷ issueAll ▷ finish

def cost (k l : ℕ) := markCost k l + (issueCost l + (1+(l*3+1)))

theorem cost_bound (k l : ℕ) : cost k l ≤ 24*(k+l+1) := by
  unfold cost markCost issueCost
  omega

structure Compiled (D : Data ι B) (t : Mem) (bs : List Key) : Prop where
  book : Book D bs t
  nodup : bs.Nodup
  keys : ∀ k, k ∈ bs ↔ ∃ i ∈ D.xs, D.key i = k
  host : hosts D t D.xs bs
  offsets : ∀ i ∈ D.xs, Code D.s (D.offset i) (t (loc 11 (D.tag i)))
  den : ∀ i ∈ D.xs, t (loc 10 (D.tag i)) = D.s

theorem compile (I : Words) (h : Input D m) (hs : m 8 = D.s) :
    ∃ t bs, Runs B I catalogue m t (cost D.k D.xs.length) ∧ Frame D m t ∧ Compiled D t bs := by
  obtain ⟨u,hu,hr⟩ := markAll_spec I h
  obtain ⟨v,bs,hv,hb⟩ := issueAll_spec I h hr
  have hf := hb.data.frame
  have he := (hf 8 (work.reg _ (by decide) (by decide) (by decide))).trans hs
  obtain ⟨t,ht,ht',hd⟩ := finish_spec I (h.preserve hf) he
  refine ⟨t,bs,hu.seq (hv.seq ht),hf.trans (ht'.mono (fun _ => edits.sub)),
    ⟨(ht' 5 (edits.reg _ (by decide) (by decide))).trans hb.book.length,?_⟩,hb.pages.nodup,
    hb.pages.keys,?_,?_,hd⟩
  · intro j hj
    obtain ⟨hl,hr,hc⟩ := hb.book.boxes j hj
    constructor <;> rw [ht' _ (edits.col _ (by decide) (by decide) _)] <;> assumption
  · intro i hi
    obtain ⟨j,hj,hk,hl⟩ := hb.ids i hi
    exact ⟨_,hj,hk,(ht' _ (edits.col _ (by decide) (by decide) _)).trans hl⟩
  · intro i hi
    rw [ht' _ (edits.col _ (by decide) (by decide) _)]
    exact (hb.data.marks i hi).bottom

end DSA.RAM.Grouping.Catalogue
