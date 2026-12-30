/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchTapeObjects
public import DSA.ReductionTapeProjection

@[expose] public section

namespace DSA.Batch.Code
open Machine

/-! Correctness of the entire padded program. The combinatorial
comparison is used only after the finite search has been decoded. -/

open Parameters.Trial

variable {n : ℕ} {X : Instance (Fin n)} {p : Params} {tag : Fin n → Fin p.Q}
    (ht : Compatible X p tag)

def instanceOf := relabel (queues ht).family.objects (perm ht)

theorem rowsOf_eq : rowsOf (source X p tag) = rows (instanceOf ht) := by
  rw [rowsOf,objects_eq ht,List.map_map]
  conv => lhs; rw [← List.ofFn_get (ids ht),List.map_ofFn]
  rfl

def winner := sweep p.g (rows (instanceOf ht)) (budget p.D)

def vector (i : Group ht) := read p.g (winner ht) ((perm ht).symm i).val

def original (i : Fin n) := vector ht ((queues ht).owner i) + (queues ht).bottom i

theorem program_eq :
    program (source X p tag) (budget p.D) =
      (height p.g (winner ht),List.ofFn (original ht)) := by
  have he : answer (source X p tag) (budget p.D) = winner ht := by
    rw [answer,rowsOf_eq ht]
    rfl
  simp only [program,he,records_eq ht,List.finRange,List.map_ofFn]
  refine Prod.ext rfl ?_
  dsimp only
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply,unpack,idx_owner ht]
  rfl

theorem unlabel {γ : Type} {m : ℕ} {Y : Instance γ} {e : Fin m ≃ γ}
    {y : Fin m → ℝ} {C : ℝ} (hy : (relabel Y e).Fits y C) :
    Y.Fits (fun i => y (e.symm i)) C := by
  refine ⟨hy.nonneg,fun i => hy.bottom _,?_,?_⟩
  · intro i
    simpa [relabel] using hy.top (e.symm i)
  intro i j hn ht
  have hm : (relabel Y e).Meet (e.symm i) (e.symm j) := by
    simpa [relabel,Instance.Meet] using ht
  simpa [relabel] using hy.sep _ _ (e.symm.injective.ne hn) hm

include ht in
theorem program_spec (hx : X.peak ≤ 1) :
    let z := program (source X p tag) (budget p.D)
    ∃ (y : Fin n → ℚ), z.2 = List.ofFn y ∧
      X.Fits (fun i => (y i:ℝ)) z.1 ∧ (z.1:ℝ) ≤ (1+5*(p.a:ℝ))*benchmark p X := by
  rw [program_eq ht]
  let R := queues ht
  have hp : (instanceOf ht).peak ≤ 2 :=
    (Reduction.relabel_peak _ _).trans (R.peak hx)
  obtain ⟨hf,hb⟩ := scaled (instanceOf ht) p (fun i => R.large (perm ht i)) hp
  have hg : R.family.objects.Fits (fun i => (vector ht i:ℝ)) (height p.g (winner ht)) :=
    unlabel (e := perm ht) (Y := R.family.objects) hf
  refine ⟨original ht,rfl,?_,?_⟩
  · have hh := R.expansion.restore (y := vector ht) hg
    simpa [Sweep.expand,original,R] using hh
  apply benchmark_bound p X
  intro H Z ρ _ W
  obtain ⟨v,hv⟩ := R.placement W
  exact hb _ ⟨_,Reduction.relabel_fits (perm ht) hv⟩

end DSA.Batch.Code
