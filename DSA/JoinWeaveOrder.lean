/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinPairsTape
public import DSA.JoinOddRows
public import DSA.JoinStackProgram

@[expose] public section

/-!
# An executable, shifted palette

The chosen order is specified by the entire input order, including
the order of ties. The left grid shifts up by one after the even
prefix. No explicit vector of unit cells is needed by the program.
-/

namespace DSA.Join.Matchings.Code
open Finset Pivot Pivot.Sparse
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι} {t : ℚ} {d : ι → ℕ}

def even (d : ι → ℕ) (i : ι) := decide (d i % 2 = 0)

def front (d : ι → ℕ) (xs : List ι) := (xs.filter (even d)).map some

def tail (d : ι → ℕ) (xs : List ι) := xs.filter (fun i => !(even d i))

def marriage (X : Instance ι) (d : ι → ℕ) (xs : List ι) :=
  weave (ordered (fun i => -X.start i) (tail d xs)) (ordered X.stop (tail d xs))

def order (X : Instance ι) (t : ℚ) (d : ι → ℕ) (xs : List ι)
    (hx : xs.Perm (X.live t).toList) : Order X t d := by
  let A := front d xs
  let B := tail d xs
  have hs : ∀ i ∈ B, i ∈ X.live t :=
    fun i hi => mem_toList.mp (hx.mem_iff.mp (List.mem_filter.mp hi).1)
  let f := fun i => -X.start i
  have hp := ordered_perm f B
  have hq := ordered_perm X.stop B
  have he : (ordered f B).length % 2 = 0 := by
    rw [hp.length_eq,List.length_append,List.length_map,List.length_replicate]
    omega
  have hw := weave_spec (hp.trans hq.symm) he
  have hh := hw.1.trans hp
  refine ⟨A,marriage X d xs,B.length%2,by omega,?_,?_,?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  · intro a ha
    rcases List.mem_append.mp (hh.mem_iff.mp ha) with ha|ha
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      have hh := (List.mem_filter.mp hi).2
      simp only [even,Bool.not_eq_true',decide_eq_false_iff_not] at hh
      change d i % 2 = 1
      omega
    · have h := (List.mem_replicate.mp ha).2
      subst a
      rfl
  · apply (List.Perm.append_left _ hh).trans
    unfold A front
    rw [← List.append_assoc,← List.map_append]
    exact List.Perm.append_right _ (((List.filter_append_perm (even d) xs).trans hx).map _)
  · intro x hx
    apply hw.2.1 _ (ordered_ascending hs ?_)
    intro i _ j hj he ha
    exact ⟨(neg_le_neg_iff.mp he).trans ha.1,hx.trans_lt (X.mem_live.mp hj).2⟩
  · intro x hx
    apply hw.2.2 _ (ordered_ascending hs ?_)
    intro i _ j hj he ha
    exact ⟨(X.mem_live.mp hj).1.trans hx,ha.2.trans_le he⟩

def grid (E : ℚ) (r : Bool) : Grid := (2,E,if r then 0 else 1)

omit [DecidableEq ι] in
theorem support (A : Order X t d) (hd : X.Integral d) (r : Bool)
    (hs : ∀ i ∈ side X t r, X.height i = 2) :
    Support X t (X.peak+3) A.bottom r (grid (size (dim d) A.evens) r) := by
  obtain ⟨P,hP⟩ := A.palette hd r hs
  refine ⟨by norm_num [grid],by cases r <;> norm_num [grid],hs,P,?_⟩
  ext k
  rw [hP]
  have he : (size (dim d) A.evens:ℚ) ≤ (k:ℚ)*2 ↔ size (dim d) A.evens ≤ 2*k := by
    rw [mul_comm]
    exact_mod_cast Iff.rfl
  cases r
  · by_cases hh : size (dim d) A.evens ≤ 2*k
    · simp [Order.translate,grid,floorAt,he.mpr hh,mul_comm]; omega
    · simp [Order.translate,grid,floorAt,he.not.mpr hh,mul_comm]; omega
  · simp [Order.translate,grid,floorAt,mul_comm]

end DSA.Join.Matchings.Code
