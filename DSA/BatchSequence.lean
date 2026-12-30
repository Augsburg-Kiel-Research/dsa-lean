/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchBlocks

@[expose] public section

/-!
# Grouping one queue of small requests
-/
namespace DSA.Batch
open Finset

variable {ι : Type}

structure Sequence (X : Instance ι) (p : Params) where
  xs : List ι
  nodup : xs.Nodup
  sorted : Queue.Ordered X xs
  tiny : ∀ i ∈ xs, X.height i ≤ p.u

namespace Sequence

variable {X : Instance ι} {p : Params} (L : Sequence X p)

def h := ((L.xs.head?).map X.height).getD p.u

theorem h_range : 0 < L.h ∧ L.h ≤ p.u := by
  unfold h
  cases he : L.xs with
  | nil => exact ⟨p.up,le_rfl⟩
  | cons i xs => exact ⟨X.pos i,L.tiny i (by simp [he])⟩

theorem heights (i : ι) (hi : i ∈ L.xs) : X.height i = L.h := by
  have hs := L.sorted
  unfold Queue.Ordered at hs
  unfold h
  cases he : L.xs with
  | nil => simp [he] at hi
  | cons j ys =>
    rw [he] at hi hs
    rcases List.mem_cons.mp hi with rfl|hi
    · rfl
    · exact ((List.pairwise_cons.mp hs).1 _ hi).2.2.symm

def pieces : Blocks :=
  ⟨L.xs.length,⌈p.B/L.h⌉₊,Nat.ceil_pos.mpr (div_pos p.bp L.h_range.1)⟩

def v := (L.pieces.b:ℚ)*L.h

theorem weight : p.B ≤ L.v ∧ L.v ≤ p.V := by
  have hp := L.h_range.1
  refine ⟨(div_le_iff₀ hp).mp (Nat.le_ceil (p.B/L.h)),?_⟩
  have hh := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
    (div_nonneg p.bp.le hp.le)).le hp.le
  apply hh.trans
  rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul,Params.V]
  linarith [show L.h ≤ p.a*p.B from L.h_range.2]

abbrev Index := L.pieces.Index

def item (i : Fin L.pieces.n) := L.xs.get i

theorem item_inj : Function.Injective L.item :=
  fun _ _ he => L.nodup.get_inj_iff.mp he

theorem ordered (i j : Fin L.pieces.n) (hij : i ≤ j) :
    X.start (L.item i) ≤ X.start (L.item j) ∧ X.stop (L.item i) ≤ X.stop (L.item j) := by
  rcases hij.eq_or_lt with rfl|h
  · exact ⟨le_rfl,le_rfl⟩
  have he := List.pairwise_iff_getElem.mp (show List.Pairwise _ _ from L.sorted) i.val j.val i.isLt j.isLt h
  exact ⟨he.1,he.2.1⟩

def embedding (j : L.Index) : Fin (L.pieces.width j) ↪ ι :=
  ⟨L.item ∘ L.pieces.atIndex j,L.item_inj.comp (L.pieces.injective j)⟩

def members (j : L.Index) := univ.map (L.embedding j)

theorem mem (j : L.Index) (i : ι) :
    i ∈ L.members j ↔ ∃ k, L.item (L.pieces.atIndex j k) = i := by
  simp [members,embedding]

theorem sub (j : L.Index) (i : ι) (hi : i ∈ L.members j) : i ∈ L.xs := by
  obtain ⟨k,rfl⟩ := (L.mem j i).mp hi
  exact List.get_mem _ _

def hull : Instance L.Index where
  start j := X.start (L.item (L.pieces.first j))
  stop j := X.stop (L.item (L.pieces.last j))
  height _ := p.V
  valid j := (X.valid _).trans_le (L.ordered _ _
    (L.pieces.within j ⟨0,L.pieces.wp j⟩).2).2
  pos _ := p.vp

theorem hulls : Hulls X L.hull L.members where
  overlap j i hi := by
    obtain ⟨k,rfl⟩ := (L.mem j i).mp hi
    have hh := L.pieces.within j k
    exact ⟨(L.ordered _ _ hh.1).1,(L.ordered _ _ hh.2).2⟩
  first j := ⟨_,(L.mem j _).mpr ⟨⟨0,L.pieces.wp j⟩,rfl⟩,rfl⟩
  last j := ⟨_,(L.mem j _).mpr ⟨⟨L.pieces.width j-1,by have := L.pieces.wp j; omega⟩,rfl⟩,rfl⟩
  order j k h i hi r hr := by
    obtain ⟨u,rfl⟩ := (L.mem j i).mp hi
    obtain ⟨v,rfl⟩ := (L.mem k r).mp hr
    exact L.ordered _ _ (L.pieces.across j k h u v).le

theorem mass (j : L.Index) : total X (L.members j) = (L.pieces.width j:ℝ)*L.h := by
  have he : (L.members j).card = L.pieces.width j := by simp [members]
  unfold total
  rw [sum_congr rfl (g := fun _ => (L.h:ℝ)) (fun i hi => by rw [L.heights _ (L.sub j i hi)]),
    sum_const,nsmul_eq_mul,he]

theorem bound (j : L.Index) : total X (L.members j) ≤ (L.v:ℝ) := by
  rw [L.mass,v,Rat.cast_mul,Rat.cast_natCast]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _))
    (Rat.cast_nonneg.mpr L.h_range.1.le)

theorem short (j : L.Index) (h : total X (L.members j) < (L.v:ℝ)) :
    j.val+1 = L.pieces.count := by
  have hh := j.isLt
  by_contra hn
  rw [L.mass,L.pieces.full _ (by omega),v,Rat.cast_mul,Rat.cast_natCast] at h
  exact lt_irrefl _ h

theorem line [DecidableEq ι] : Line X L.hull L.members L.xs.toFinset (L.v:ℝ) where
  toHulls := L.hulls
  positive := Rat.cast_pos.mpr (p.bp.trans_le L.weight.1)
  sub j _ hi := List.mem_toFinset.mpr (L.sub j _ hi)
  dis j k hn := by
    apply disjoint_left.mpr
    intro i hi hk
    obtain ⟨u,hu⟩ := (L.mem j i).mp hi
    obtain ⟨v,hv⟩ := (L.mem k i).mp hk
    exact hn (L.pieces.unique _ _ u v (L.item_inj (hu.trans hv.symm)))
  bound := L.bound
  short := by
    apply card_le_one.mpr
    intro i hi j hj
    exact Fin.ext (Nat.succ.inj ((L.short i (mem_filter.mp hi).2).trans
      (L.short j (mem_filter.mp hj).2).symm))

end Sequence
end DSA.Batch
