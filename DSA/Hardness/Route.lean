/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Equiv.Sum

@[expose] public section

/-!
## Routing copies to positions of a coordinate list

The input labels of a copy are its coordinate value and its membership
in the marked set. The output labels are the value at its destination
and whether this position is distinguished. We match the two fibers
separately for every pair of labels.
-/

namespace DSA.Hardness
open Finset

private theorem permByFiber {α β : Type} [Fintype α] [DecidableEq β]
    (source dest : α → β)
    (counts : ∀ x, (univ.filter (fun i => source i = x)).card =
      (univ.filter (fun i => dest i = x)).card) :
    ∃ f : Equiv.Perm α, ∀ i, dest (f i) = source i := by
  let e (x : β) : {i // source i = x} ≃ {i // dest i = x} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype] using counts x)
  refine ⟨(Equiv.sigmaFiberEquiv source).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv dest)), ?_⟩
  intro i
  exact (e (source i) ⟨i, rfl⟩).property

variable {m q k : ℕ}

private theorem copies (v : Fin m → Fin q) (x : Fin q) :
    (univ.filter (fun i : Fin m × Fin k => v i.1 = x)).card =
      (univ.filter (fun i => v i = x)).card * k := by
  have he : univ.filter (fun i : Fin m × Fin k => v i.1 = x) =
      (univ.filter (fun i => v i = x)) ×ˢ (univ : Finset (Fin k)) := by
    ext i
    simp
  rw [he, card_product, card_univ, Fintype.card_fin]

/-- A perfect matching uses k=1 and a double cover uses k=2. A marked
copy goes to a distinguished position, and each position receives its
k copies exactly once. Different coordinates may use different permutations
while sharing the very same marked set. -/
theorem route (v w : Fin m → Fin q) (hq : q ≤ m)
    (hw : ∀ i, i.val < q → (w i).val = i.val)
    (hmul : ∀ x, (univ.filter (fun i => w i = x)).card =
      (univ.filter (fun i => v i = x)).card)
    (marks : Finset (Fin m × Fin k))
    (hmark : ∀ x, (marks.filter (fun i => v i.1 = x)).card = k) :
    ∃ f : Equiv.Perm (Fin m × Fin k), ∀ i,
      w (f i).1 = v i.1 ∧ ((f i).1.val < q ↔ i ∈ marks) := by
  let src (i : Fin m × Fin k) := (v i.1, decide (i ∈ marks))
  let dst (i : Fin m × Fin k) := (w i.1, decide (i.1.val < q))
  have counts (label : Fin q × Bool) :
      (univ.filter (fun i => src i = label)).card =
      (univ.filter (fun i => dst i = label)).card := by
    obtain ⟨x,b⟩ := label
    let A := univ.filter (fun i : Fin m × Fin k => v i.1 = x)
    let B := univ.filter (fun i : Fin m × Fin k => w i.1 = x)
    have hab : A.card = B.card := by
      unfold A B
      rw [copies, copies, hmul]
    have ha : (A.filter (fun i => i ∈ marks)).card = k := by
      refine Eq.trans ?_ (hmark x)
      congr 1
      ext i
      simp [A, and_comm]
    have hb : (B.filter (fun i => i.1.val < q)).card = k := by
      let p : Fin m := ⟨x.val, lt_of_lt_of_le x.isLt hq⟩
      have he : B.filter (fun i => i.1.val < q) = ({p} : Finset (Fin m)) ×ˢ univ := by
        ext ⟨i,j⟩
        simp only [B, mem_filter, mem_univ, true_and, mem_product, mem_singleton, and_true]
        constructor
        · rintro ⟨h, hi⟩
          exact Fin.ext ((hw i hi).symm.trans (congrArg Fin.val h))
        · rintro rfl
          exact ⟨Fin.ext (hw p x.isLt), x.isLt⟩
      rw [he, card_product, card_singleton, card_univ, Fintype.card_fin, one_mul]
    have pos : (A.filter (fun i => i ∈ marks)).card =
        (B.filter (fun i => i.1.val < q)).card := ha.trans hb.symm
    have neg : (A.filter (fun i => i ∉ marks)).card =
        (B.filter (fun i => ¬i.1.val < q)).card := by
      have := card_filter_add_card_filter_not (s := A) (fun i => i ∈ marks)
      have := card_filter_add_card_filter_not (s := B) (fun i => i.1.val < q)
      omega
    cases b
    · simpa [src, dst, A, B, filter_filter] using neg
    · simpa [src, dst, A, B, filter_filter] using pos
  obtain ⟨f, hf⟩ := permByFiber src dst counts
  refine ⟨f, fun i => ?_⟩
  simpa [src, dst] using hf i

end DSA.Hardness
