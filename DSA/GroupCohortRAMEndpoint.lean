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


open DSA.Machine.Tiny

variable {b : Bool}

def endpoint (D : Data ι B) (b : Bool) (i : ι) :=
  if b then -D.X.stop i else D.X.start i

def stamp (D : Data ι B) (m : Mem) (b : Bool) (i : ι) :=
  if b then D.h - m (loc 4 (D.tag i)) else m (loc 3 (D.tag i))

def packed (D : Data ι B) (m : Mem) (b : Bool) (i : ι) :=
  stamp D m b i * D.n + D.tag i

def readTime (b : Bool) (e : E) :=
  if b then reg 9 - row 4 e else row 3 e

def fillTime (b : Bool) :=
  let e := label (reg 16)
  set slot (readTime b e * reg 10 + e)

theorem Input.packed (g : Input D m) (b : Bool) (i : ι) (hi : i ∈ D.xs) :
    Cohort.packed D m b i < D.cap := by
  have he : stamp D m b i ≤ D.h := by
    cases b
    · exact g.starts i hi
    · exact Nat.sub_le _ _
  have := Nat.mul_le_mul_right D.n he
  have := D.tag_lt i hi
  unfold Cohort.packed Data.cap U
  rw [Nat.add_mul,one_mul]
  omega

theorem Input.stamp_lt (g : Input D m) (b : Bool) (i j : ι) (hi : i ∈ D.xs)
    (hj : j ∈ D.xs) : stamp D m b i < stamp D m b j ↔ endpoint D b i < endpoint D b j := by
  cases b
  · exact (g.start _ hi).lt (g.start _ hj) D.time
  · simp only [stamp,endpoint,ite_true,neg_lt_neg_iff,← (g.stop _ hj).lt (g.stop _ hi) D.time]
    have := g.stops i hi
    have := g.stops j hj
    omega

variable [DecidableEq ι]

theorem Input.before (g : Input D m) (b : Bool) (i j : ι) (hi : i ∈ D.xs)
    (hj : j ∈ D.xs) (he : By D (Cohort.packed D m b) i j) :
    DSA.Machine.Tiny.before D.tag (endpoint D b) i j := by
  have ht := D.tag_lt i hi
  have hu := D.tag_lt j hj
  have hle : Cohort.packed D m b i ≤ Cohort.packed D m b j := he.elim le_of_lt (·.1.le)
  unfold Cohort.packed at hle
  simp only [DSA.Machine.Tiny.before,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  rcases lt_trichotomy (stamp D m b i) (stamp D m b j) with hl|hl|hl
  · exact .inl ((g.stamp_lt _ _ _ hi hj).mp hl)
  · have eq : endpoint D b i = endpoint D b j := by
      apply le_antisymm <;> apply le_of_not_gt
      · rw [← g.stamp_lt _ _ _ hj hi,hl]
        exact lt_irrefl _
      · rw [← g.stamp_lt _ _ _ hi hj,hl]
        exact lt_irrefl _
    rw [hl] at hle
    refine .inr ⟨eq,lt_of_le_of_ne (by omega) ?_⟩
    intro ht
    have hij := D.tag.injective ht
    subst i
    exact he.elim (lt_irrefl _) (fun h => (lt_irrefl _) h.2)
  · have hh := Nat.mul_le_mul_right D.n hl
    rw [Nat.succ_mul] at hh
    omega

omit [DecidableEq ι] in
theorem Input.fillTime (g : Input D m) (I : Words) (b : Bool) (t : Mem)
    (hf : Frame D Empty m t) (j : ℕ) (hj : j < D.xs.length) (hc : t 16 = j) :
    Runs B I (Cohort.fillTime b) t (write t (D.a+j) (Cohort.packed D m b D.xs[j])) 3 := by
  let i := D.xs[j]
  have hi : i ∈ D.xs := List.getElem_mem _
  have h := g.safe hf
  have hs : Term B I t slot (D.a+j) := (register h.base).add (register hc)
  have he : Term B I t (Cohort.label (reg 16)) (D.tag i) := h.label (register hc) hj
  have ht : Term B I t (readTime b (Cohort.label (reg 16))) (stamp D m b i) := by
    cases b
    · exact (at_loc he 3).get (hf.col (by decide) id (D.tag_lt i hi))
    · exact (register h.horizon).sub ((at_loc he 4).get
        (hf.col (by decide) id (D.tag_lt i hi))) (g.stops _ hi)
  have hb := (g.packed b i hi).le.trans D.bound
  exact (hs.save ((ht.mul (register h.tags)).add he) hb (by decide)
    (by cases b <;> decide)).weaken (by decide)

theorem sortTime_spec (I : Words) (g : Input D m) (b : Bool) :
    ∃ t ys, Runs B I (byKey (fillTime b)) m t (sortCost D.xs.length D.cap) ∧
      Frame D Empty m t ∧ InOrder D t ys ∧ ys.Perm D.xs ∧
      ys.Pairwise (fun i j => before D.tag (endpoint D b) i j = true) := by
  obtain ⟨t,ys,ht,hf,_,ho,hp,hs⟩ :=
    byKey_spec g (fun i hi => (g.packed b i hi).le) (g.fillTime I b)
  exact ⟨t,ys,ht,hf,ho,hp,hs.imp_of_mem fun {i j} hi hj =>
    g.before b i j (hp.mem_iff.mp hi) (hp.mem_iff.mp hj)⟩

end DSA.RAM.Grouping.Cohort
