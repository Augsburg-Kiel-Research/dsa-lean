/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMOrdinaryHulls
public import DSA.GroupCohortRAMOrdinaryMatch

@[expose] public section

namespace DSA.RAM.Grouping.Catalogue
open Exact Exact.Term
open scoped DSA.RAM.Block

/-!
# Ordinary boxes on the exact RAM

The input contains the members in group order, internally sorted by
original tag. Ordinals in column 30 start at zero. In four linear scans,
the program initializes group summaries, computes whole-group hulls
and bottom offsets, emits the occupied boxes, and records the common
denominator. All box IDs are dense. A nominal box uses the full hull
of the group even if few members are assigned to that box.
-/

open DSA.Box DSA.Box.Ordinary DSA.Machine.Tiny Finset

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {τ : ℚ}
    {J S : Finset ι} {xs : List ι} {gs : List (List ι)}
    {P : Plan X τ J S (labels gs)} {tag : ι ↪ ℕ}
    {B s w h n i k : ℕ} {m t : Mem}



structure Output (P : Plan X τ J S (labels gs)) (tag : ι ↪ ℕ) (s w : ℕ) (ht : 0 < τ)
    (t : Mem) (e : P.Label ≃ Fin (t 5)) : Prop where
  count : t 5 = Fintype.card P.Label
  start : ∀ b, Code w ((P.boxes ht).start b) (t (loc 12 (e b).val))
  stop : ∀ b, Code w ((P.boxes ht).stop b) (t (loc 13 (e b).val))
  height : ∀ b, Code s ((P.boxes ht).height b) (t (loc 14 (e b).val))
  host : ∀ i : ↥(J \ S), t (loc 9 (tag i.val)) = (e (P.assigned i)).val
  offset : ∀ i, Code s (P.offset (P.owner i) i.val) (t (loc 11 (tag i.val)))
  den : ∀ i : ↥(J \ S), t (loc 10 (tag i.val)) = s

variable [Fintype ι] (d : Setup X tag τ gs s w h n B) (hf : Family X τ J S (labels gs))

theorem output {bs : List Key} (hu : Input (instanceData d (plan d hf)) m)
    (hc : Compiled (instanceData d (plan d hf)) t bs) :
    ∃ e, Output (plan d hf) tag s w d.pos t e := by
  let P := plan d hf
  let D := instanceData d P
  obtain ⟨f,he⟩ := dense d hf hc
  let e : P.Label ≃ Fin (t 5) := f.trans (finCongr hc.book.length.symm)
  have hb (b : P.Label) : BoxAt D t (e b).val (pairKey P b) := by
    have hh := hc.book.boxes _ (f b).isLt
    have hh' : bs[(f b).val] = pairKey P b := he b
    rw [hh'] at hh
    exact hh
  refine ⟨e,?_,?_,?_,fun b => (hb b).height,?_,?_,?_⟩
  · exact (Fintype.card_fin _).symm.trans (Fintype.card_congr e.symm)
  · intro b
    have hl := (hb b).start
    change Code w (D.left (listing P) (ordinal gs b.1)) _ at hl
    have hh := left_eq d P b.1 hu
    change D.left (listing P) (ordinal gs b.1) = _ at hh
    rw [hh] at hl
    exact hl
  · intro b
    have hr := (hb b).stop
    change Code w (D.right (listing P) (ordinal gs b.1)) _ at hr
    have hh := right_eq d P b.1 hu
    change D.right (listing P) (ordinal gs b.1) = _ at hh
    rw [hh] at hr
    exact hr
  · intro i
    obtain ⟨j,hj,hk,hl⟩ := hc.host i (listing_mem P i)
    have hget : bs.get ⟨j,hj⟩ = bs.get (f (P.assigned i)) :=
      (hk.trans (key_eq d hf i)).trans (he (P.assigned i)).symm
    exact hl.trans (congrArg Fin.val ((List.nodup_iff_injective_get.mp hc.nodup) hget))
  · intro i
    have ht := hc.offsets i (listing_mem P i)
    rw [offset_eq d hf i] at ht
    exact ht
  · exact fun i => hc.den i (listing_mem P i)

theorem spec (I : Words) (hu : Code s (τ^18) (m 0)) (h₈ : m 8 = s)
    (h₉ : m 9 = h) (h₅₅ : m 55 = gs.length) (h₅₆ : m 56 = gs.flatten.length)
    (hl : ArrayOf m 29 tag gs.flatten) (hg : Cohort.Col m 30 (Cohort.numbers gs 0))
    (ht : ∀ i, Code s (X.height i) (m (loc 2 (tag i))))
    (ha : ∀ i, Code w (X.start i) (m (loc 3 (tag i))))
    (hb : ∀ i, Code w (X.stop i) (m (loc 4 (tag i))))
    (ha' : ∀ i, m (loc 3 (tag i)) ≤ h) (hb' : ∀ i, m (loc 4 (tag i)) ≤ h) :
    ∃ t, Runs B I catalogue m t (cost gs.length gs.flatten.length) ∧ Area (work n) m t ∧
      ∃ e, Output (Stacking.layout tag hf d.pos d.tiny) tag s w d.pos t e := by
  have hu' := source d (plan d hf) hu h₉ h₅₅ h₅₆ hl hg ht ha hb ha' hb'
  obtain ⟨t,bs,hr,hf',hc⟩ := compile I hu' h₈
  change Runs B I catalogue m t (cost gs.length (listing (plan d hf)).length) at hr
  rw [listing_length] at hr
  exact ⟨_,hr,hf',output d hf hu' hc⟩

theorem setup_of_compute {rs : List ι} {N : ℕ} (u : Assumptions X τ)
    (hf : Family X τ univ rs.toFinset (labels gs))
    (hn : ∀ i, tag i < n) (ho : xs.Pairwise (fun i j => tag i < tag j))
    (hg : ∀ g ∈ gs, g.Sublist xs)
    (f : ι → ℕ) (he : (compute X tag τ xs N).out = Machine.Tiny.Forest.answer X tag rs gs f)
    (hs : 0 < s) (hw : 0 < w) (hh : h ≤ B) (hb : n ≤ B) (hu : s ≤ B) :
    Setup X tag τ gs s w h n B := by
  have hx : xs.Nodup := ho.imp (fun h => fun e => by subst_vars;exact lt_irrefl _ h)
  exact ⟨u.pos,u.small.trans (by norm_num),u.peak,u.tiny,hw,hs,hh,hb,hu,hn,
    distinct u hn hx f he hf,fun g h => ho.sublist (hg g h)⟩

end DSA.RAM.Grouping.Catalogue
