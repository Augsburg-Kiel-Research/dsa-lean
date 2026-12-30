/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Triples
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Logic.Equiv.Sum

@[expose] public section

/-!
## Cyclic order on the occurrences of a variable

Number the positions of clause c by 3c, 3c+1, 3c+2. The cycle for v
visits its positions in increasing order and wraps at the last one.
Empty fibers need no special case. On a singleton the permutation is
the identity.
-/

namespace DSA.Hardness.Triples
open Finset

variable {M V : ℕ} (F : Formula M V)

namespace OccurrenceOrder

/-- The numbers of the positions carrying variable v. -/
def positions (v : Fin V) : Finset (Fin (M*3)) :=
  univ.filter (fun k => F.var (finProdFinEquiv.symm k) = v)

/-- Decode the position numbers, preserving the variable. -/
def decode (v : Fin V) : ↥(positions F v) ≃ {i : Occ M // F.var i = v} where
  toFun k := ⟨finProdFinEquiv.symm k.val, (mem_filter.mp k.property).2⟩
  invFun i := ⟨finProdFinEquiv i.val, mem_filter.mpr ⟨mem_univ _, by
    rw [Equiv.symm_apply_apply]; exact i.property⟩⟩
  left_inv k := Subtype.ext (finProdFinEquiv.apply_symm_apply k.val)
  right_inv i := Subtype.ext (finProdFinEquiv.symm_apply_apply i.val)

theorem position_count (v : Fin V) :
    (positions F v).card = (univ.filter (fun i => F.var i = v)).card := by
  have he := Fintype.card_congr (decode F v)
  have hset : univ.filter (fun x => x ∈ positions F v) = positions F v := by
    ext x
    simp
  simpa only [Fintype.card_subtype, hset] using he

/-- Group the occurrences by variable and enumerate each group in order. -/
def enumerate : (Σ v, Fin (positions F v).card) ≃ Occ M :=
  (Equiv.sigmaCongrRight (fun v =>
    ((positions F v).orderIsoOfFin rfl).toEquiv.trans (decode F v))).trans
      (Equiv.sigmaFiberEquiv F.var)

theorem var_enumerate (v : Fin V) (x : Fin (positions F v).card) :
    F.var (enumerate F ⟨v,x⟩) = v :=
  (decode F v ((positions F v).orderIsoOfFin rfl x)).property

/-- The order on a fiber is increasing in the original position numbers. -/
theorem increasing (v : Fin V) :
    StrictMono (fun x : Fin (positions F v).card => finProdFinEquiv (enumerate F ⟨v,x⟩)) := by
  intro x y h
  let order := (positions F v).orderIsoOfFin rfl
  change finProdFinEquiv (finProdFinEquiv.symm (order x).val) <
    finProdFinEquiv (finProdFinEquiv.symm (order y).val)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact order.strictMono h

/-- Rotate within each group. -/
def rotate : Equiv.Perm (Occ M) :=
  (enumerate F).symm.trans
    ((Equiv.sigmaCongrRight (fun v => finRotate (positions F v).card)).trans (enumerate F))

theorem rotate_enumerate (v : Fin V) (x : Fin (positions F v).card) :
    rotate F (enumerate F ⟨v,x⟩) = enumerate F ⟨v,finRotate _ x⟩ := by
  unfold rotate
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem same (i : Occ M) : F.var (rotate F i) = F.var i := by
  obtain ⟨⟨v, x⟩, rfl⟩ := (enumerate F).surjective i
  rw [rotate_enumerate, var_enumerate, var_enumerate]

/-- Every occurrence of v can be reached from any other in strictly
fewer steps than the number of occurrences. -/
theorem reach (i j : Occ M) (h : F.var i = F.var j) :
    ∃ n < (positions F (F.var i)).card, (rotate F)^[n] i = j := by
  obtain ⟨⟨v, x⟩, rfl⟩ := (enumerate F).surjective i
  obtain ⟨⟨w, y⟩, rfl⟩ := (enumerate F).surjective j
  rw [var_enumerate, var_enumerate] at h
  subst w
  rw [var_enumerate]
  let : NeZero (positions F v).card := x.neZero
  have hc : Function.Semiconj (fun z => enumerate F ⟨v,z⟩) (finRotate _) (rotate F) :=
    fun z => (rotate_enumerate F v z).symm
  refine ⟨(y-x).val, (y-x).isLt, ?_⟩
  rw [← hc.iterate_right _ x, ← finCycle_eq_finRotate_iterate, finCycle_apply, add_sub_cancel]

end OccurrenceOrder

/-- The cycle choices of the matching construction, in clause order. -/
def cycle : Cycle F where
  next := OccurrenceOrder.rotate F
  same := OccurrenceOrder.same F
  reach i j h := by
    obtain ⟨n, _, hn⟩ := OccurrenceOrder.reach F i j h
    exact ⟨n, hn⟩

theorem cycle_reach_lt {b : ℕ} (hb : F.Bounded b) (i j : Occ M)
    (h : F.var i = F.var j) : ∃ n < b, ((cycle F).next)^[n] i = j := by
  obtain ⟨n, hn, he⟩ := OccurrenceOrder.reach F i j h
  rw [OccurrenceOrder.position_count] at hn
  exact ⟨n, lt_of_lt_of_le hn (hb _), he⟩

end DSA.Hardness.Triples
