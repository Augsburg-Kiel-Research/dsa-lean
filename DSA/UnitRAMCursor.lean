/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.UnitRAMStable

@[expose] public section

/-!
# Two cursors for alternating strips

Read at most the next k live labels. Removed labels are disabled
by point updates to the same table regardless of which cursor took
them. A later visit from the opposite cursor just advances past them.
-/
namespace DSA.Box.Fast
open Finset Algorithm
variable {ι : Type} {X : Instance ι} {b s m n d R : ℕ} {u : ℚ} {ms : List ℚ}
    {xs ys zs : List ι}

structure Read (ι : Type) where
  chosen : List ι
  tail : List ι
  checks : ℕ

def fetch (p : ι → Bool) : ℕ → List ι → Read ι
  | 0, xs => ⟨[],xs,0⟩
  | _+1, [] => ⟨[],[],0⟩
  | k+1, i :: xs =>
    if p i then
      let v := fetch p k xs
      ⟨i::v.chosen,v.tail,v.checks+1⟩
    else
      let v := fetch p (k+1) xs
      ⟨v.chosen,v.tail,v.checks+1⟩

theorem fetch_spec (p : ι → Bool) (k : ℕ) (xs : List ι) :
    let v := fetch p k xs
    v.chosen = (xs.filter p).take k ∧ v.tail.filter p = (xs.filter p).drop k ∧
      v.checks + v.tail.length = xs.length ∧ v.chosen.length ≤ v.checks := by
  induction xs generalizing k with
  | nil => cases k <;> simp [fetch]
  | cons i xs ih =>
    cases k with
    | zero => simp [fetch]
    | succ k =>
      by_cases he : p i = true
      · obtain ⟨ha,hb,hc,hd⟩ := ih k
        simp [fetch,he,ha,hb]
        rw [ha,List.length_take] at hd
        omega
      · obtain ⟨ha,hb,hc,hd⟩ := ih (k+1)
        simp [fetch,he,ha,hb]
        rw [ha,List.length_take] at hd
        omega

variable [DecidableEq ι]

def disable : List ι → (ι → Bool) → ι → Bool
  | [], p => p
  | i::xs, p => disable xs (Function.update p i false)

theorem disable_eq (p : ι → Bool) (xs : List ι) (i : ι) :
    disable xs p i = (decide (i ∉ xs) && p i) := by
  induction xs generalizing p with
  | nil => simp [disable]
  | cons j xs ih =>
    rw [disable,ih]
    by_cases h : i = j <;> simp [h,Function.update]

theorem live (p : ι → Bool) (xs ys : List ι) :
    ys.filter (disable xs p) = (ys.filter p).filter (fun i => decide (i ∉ xs)) := by
  rw [List.filter_filter]
  exact List.filter_congr (fun i _ => disable_eq p xs i)

theorem remove_prefix (hd : xs.Nodup) (k : ℕ) :
    xs.filter (fun i => decide (i ∉ xs.take k)) = xs.drop k := by
  let p := fun i => decide (i ∉ xs.take k)
  have he : xs.take k ++ xs.drop k = xs := List.take_append_drop _ _
  have hs := List.nodup_append.mp (show (xs.take k ++ xs.drop k).Nodup from he.symm ▸ hd)
  have ha : (xs.take k).filter p = [] :=
    List.filter_eq_nil_iff.mpr (fun i hi => by simp [p,hi])
  have hb : (xs.drop k).filter p = xs.drop k :=
    List.filter_eq_self.mpr fun i hi => decide_eq_true (fun h => hs.2.2 i h i hi rfl)
  change xs.filter p = _
  calc
    _ = (xs.take k ++ xs.drop k).filter p := congrArg (List.filter p) he.symm
    _ = _ := by rw [List.filter_append,ha,hb,List.nil_append]

variable {p : ι → Bool} {A B : Stable ι}

structure Paired (A B : Stable ι) (p : ι → Bool) (xs ys : List ι) : Prop where
  nodup : (xs.filter p).Nodup
  left : A.order.sort (ys.filter p) = xs.filter p
  right : B.order.sort (xs.filter p) = ys.filter p

theorem Paired.step (h : Paired A B p xs ys) (k : ℕ) :
    let v := fetch p k xs
    let q := disable v.chosen p
    v.tail.filter q = (xs.filter p).drop k ∧ Paired B A q ys v.tail := by
  let v := fetch p k xs
  let q := disable v.chosen p
  let f := fun i => decide (i ∉ v.chosen)
  obtain ⟨ha,hb,_,_⟩ := fetch_spec p k xs
  have hc : (xs.filter p).filter f = (xs.filter p).drop k := by
    unfold f v
    rw [ha,remove_prefix h.nodup]
  have he : v.tail.filter q = (xs.filter p).drop k := by
    rw [live,hb,← hc]
    simp [f,List.filter_filter]
  have hd : (ys.filter p).Nodup := by rw [← h.right];exact (B.order.perm _).nodup_iff.mpr h.nodup
  have hg : ys.filter q = (ys.filter p).filter f := live _ _ _
  refine ⟨he,⟨?_,?_,?_⟩⟩
  · rw [hg]
    exact hd.filter f
  · rw [he,← hc,B.filter h.nodup,h.right,hg]
  · rw [he,← hc,hg,A.filter hd,h.left]

end DSA.Box.Fast
