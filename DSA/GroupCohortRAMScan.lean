/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMSort

@[expose] public section

namespace DSA.RAM.Grouping.Cohort
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v r d x : ℕ} {P Q : ℕ → Prop} {ys zs : List ι} {f : ι → ℕ}


theorem point {i : ι} {ws : List ι} (h : ys = zs ++ i::ws) :
    ∃ hj : zs.length < ys.length, ys[zs.length] = i := by
  subst ys
  refine ⟨by simp,?_⟩
  rw [List.getElem_append_right le_rfl]
  simp

/-- The scan invariant records its processed prefix. The step gets a
decomposition around the current item, including the remaining tail. -/
theorem scanningList {c : Cmd} {w : ℕ} (R : List ι → Mem → Prop)
    (hlen : ys.length ≤ B)
    (control : ∀ zs, zs.Sublist ys → ∀ u, R zs u → u 16 = zs.length ∧ u 13 = ys.length)
    (step : ∀ zs i ws, ys = zs ++ i::ws → ∀ u, R zs u →
      ∃ v, Runs B I c u v w ∧ v 16 = zs.length ∧ R (zs++[i]) (write v 16 (zs.length+1)))
    (init : R [] (write m 16 0)) :
    ∃ t, Runs B I (scan 16 (reg 13) c) m t (1+(ys.length*(w+1+1)+1)) ∧ R ys t := by
  let S (j : ℕ) (u : Mem) := R (ys.take j) u
  have hc (j) (hj : j ≤ ys.length) (u : Mem) (hu : S j u) :
      u 16 = j ∧ Term B I u (reg 13) ys.length := by
    obtain ⟨he,hf⟩ := control _ (List.take_sublist j ys) _ hu
    exact ⟨he.trans (List.length_take_of_le hj),register hf⟩
  have hb (j) (hj : j < ys.length) (u : Mem) (hu : S j u) :
      ∃ v, Runs B I c u v w ∧ v 16 = j ∧ S (j+1) (write v 16 (j+1)) := by
    have hh := (List.take_append_drop j ys).symm
    rw [List.drop_eq_getElem_cons hj] at hh
    obtain ⟨v,hv,he,hg⟩ := step _ _ _ hh u hu
    rw [List.length_take_of_le hj.le] at he hg
    refine ⟨v,hv,he,?_⟩
    unfold S; rw [List.take_succ_eq_append_getElem hj]
    exact hg
  obtain ⟨t,ht,hr⟩ := scanning S hc hlen hb (show S 0 _ from init)
  exact ⟨t,ht,by simpa only [S,List.take_length] using hr⟩

theorem Data.loc_lt (D : Data ι B) (hd : d < 32) (hi : i < D.n) : loc d i < D.a := by
  have := D.room
  unfold loc at *
  omega

variable [DecidableEq ι]

theorem InOrder.current {i : ι} {ws : List ι}
    (h : InOrder D m ys) (g : Input D m) (hp : ys.Perm D.xs)
    (hc : m 16 = zs.length) (hs : ys = zs ++ i::ws) :
    Term B I m (sorted (reg 16)) (D.tag i) := by
  obtain ⟨hj,hi⟩ := point hs
  exact (h.select g hp (register hc) hj).eq (congrArg D.tag hi)

theorem InOrder.index {i : ι} {ws : List ι}
    (h : InOrder D m ys) (g : Input D m)
    (hc : m 16 = zs.length) (hs : ys = zs ++ i::ws) :
    Term B I m (Cohort.atSlot (reg 16)) (D.pos i) := by
  obtain ⟨hj,hi⟩ := point hs
  exact (h.atSlot g (register hc) hj).eq (congrArg D.pos hi)

end DSA.RAM.Grouping.Cohort
