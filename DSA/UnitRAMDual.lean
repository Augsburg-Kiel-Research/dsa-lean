/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.UnitRAMCursor

@[expose] public section

/-!
# Linear total cursor traffic

Each cursor advances monotonically. Sorting a selected strip uses
only its own labels. The alternating phase has at most two reads
and one deletion per label, regardless of ties or strip width.
-/
namespace DSA.Box.Fast
open Finset Algorithm
variable {ι : Type} {X : Instance ι} {b s m n d R : ℕ} {u : ℚ} {ms : List ℚ}
    {xs ys zs : List ι}

structure Strips (ι : Type) where
  boxes : List (List ι)
  reads : ℕ
  writes : ℕ

variable [DecidableEq ι] {A B : Stable ι} {p : ι → Bool}

def alternate (b s : ℕ) : ℕ → Stable ι → Stable ι → (ι → Bool) → List ι → List ι → Strips ι
  | 0, _, _, _, _, _ => ⟨[],0,0⟩
  | n+1, A, B, p, xs, ys =>
    let v := fetch p (b*s) xs
    let l := batches b s (B.order.sort v.chosen)
    let w := alternate b s n B A (disable v.chosen p) ys v.tail
    ⟨l ++ w.boxes, v.checks + w.reads, v.chosen.length + w.writes⟩

theorem alternate_spec (h : Paired A B p xs ys) (n b s : ℕ) :
    let w := alternate b s n A B p xs ys
    w.boxes = strips b s n A.order B.order (ys.filter p) ∧
      w.reads ≤ xs.length + ys.length ∧ w.writes ≤ (xs.filter p).length := by
  induction n generalizing A B p xs ys with
  | zero => simp [alternate,strips]
  | succ n ih =>
    let k := b*s
    let v := fetch p k xs
    let q := disable v.chosen p
    let w := alternate b s n B A q ys v.tail
    obtain ⟨he,h'⟩ := h.step k
    obtain ⟨ha,hb,hc,_⟩ := fetch_spec p k xs
    obtain ⟨hw,hr,ht⟩ := ih h'
    rw [alternate,strips]
    dsimp only
    refine ⟨?_,?_,?_⟩
    · rw [h.left,hw,he,ha]
    · unfold k at hc hr
      omega
    · have ht' : w.writes ≤ (ys.filter q).length := ht
      have hh : (ys.filter q).length = (v.tail.filter q).length := by
        rw [← h'.left]
        exact (B.order.perm _).length_eq
      have htail : w.writes ≤ ((xs.filter p).drop k).length := ht'.trans_eq (hh.trans
        (congrArg List.length he))
      have hc' : v.chosen.length = min k (xs.filter p).length :=
        (congrArg List.length ha).trans List.length_take
      rw [List.length_drop] at htail
      change v.chosen.length + w.writes ≤ _
      omega

def liveAll (_ : ι) := true

theorem prepared (A B : Stable ι) (hd : xs.Nodup) (m : ℕ) :
    let ys := (A.order.sort xs).drop m
    let zs := (B.order.sort ys).drop m
    Paired A B liveAll (A.order.sort zs) zs := by
  let ys := (A.order.sort xs).drop m
  let us := B.order.sort ys
  have hy : ys.Nodup := ((A.order.perm xs).nodup_iff.mpr hd).sublist (List.drop_sublist _ _)
  have hu : us.Nodup := (B.order.perm ys).nodup_iff.mpr hy
  have hv : (us.drop m).Nodup := hu.sublist (List.drop_sublist _ _)
  have ho : A.Sorted ys := List.Pairwise.drop (A.sorted xs)
  have he : B.order.sort (A.order.sort us) = us := Stable.reorder B ho hy
  let f := fun i => decide (i ∉ us.take m)
  have hr : B.order.sort (A.order.sort (us.drop m)) = us.drop m := by
    have hh : us.filter f = us.drop m := remove_prefix hu m
    rw [← hh,A.filter hu,B.filter ((A.order.perm us).nodup_iff.mpr hu),he]
  have h₀ (zs : List ι) : zs.filter liveAll = zs := List.filter_eq_self.mpr fun _ _ => rfl
  constructor <;> simp only [h₀]
  · exact (A.order.perm _).nodup_iff.mpr hv
  · exact hr

def startOrder (X : Instance ι) : Stable ι where
  rel i j := decide (X.start i ≤ X.start j)
  trans _ _ _ hij hjk := decide_eq_true (le_trans (of_decide_eq_true hij) (of_decide_eq_true hjk))
  total i j := by simp [le_total]

def endOrder (X : Instance ι) : Stable ι where
  rel i j := decide (X.stop j ≤ X.stop i)
  trans _ _ _ hij hjk := decide_eq_true (le_trans (of_decide_eq_true hjk) (of_decide_eq_true hij))
  total i j := by simp [le_total]

def alternating (X : Instance ι) (b s : ℕ) (xs : List ι) :=
  let m := b*s*s
  let ys := (byStart X).sort xs
  let zs := (byStop X).sort (ys.drop m)
  let rest := zs.drop m
  alternate b s rest.length (startOrder X) (endOrder X) liveAll ((byStart X).sort rest) rest

theorem alternating_spec (X : Instance ι) (b s : ℕ) (hd : xs.Nodup) :
    let w := alternating X b s xs
    w.boxes = (cohort X b s xs).ordinary ∧ w.reads ≤ 2*xs.length ∧ w.writes ≤ xs.length := by
  let m := b*s*s
  let ys := (byStart X).sort xs
  let zs := (byStop X).sort (ys.drop m)
  let rest := zs.drop m
  have hp : Paired (startOrder X) (endOrder X) liveAll ((byStart X).sort rest) rest :=
    prepared _ _ hd m
  obtain ⟨he,hr,hw⟩ := alternate_spec hp rest.length b s
  have h₀ (xs : List ι) : xs.filter liveAll = xs := List.filter_eq_self.mpr fun _ _ => rfl
  rw [h₀] at he hw
  rw [((byStart X).perm rest).length_eq] at hr hw
  have hl : rest.length ≤ xs.length := by
    unfold rest zs ys
    rw [List.length_drop,((byStop X).perm _).length_eq,List.length_drop,
      ((byStart X).perm _).length_eq]
    omega
  exact ⟨he,hr.trans (by omega),hw.trans hl⟩

end DSA.Box.Fast
