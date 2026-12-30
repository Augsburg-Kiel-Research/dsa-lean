/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveQueue

/-!
# Disjoint envelopes in used gaps give the geometric checks

The geometric data for a label pair at a slot consist of the charged
requests and their gaps. A guard on either side keeps each envelope in
the gap and the two neighboring cells. Only atoms in the useful subset
need to pass the old-index test.
-/

@[expose] public section

namespace DSA.Reserve

open Finset Demand

variable {A X T I B : Type*} {D S : ℕ}

def successor (i : Fin D) : Option (Fin D) :=
  if h : i.val + 1 < D then some ⟨_,h⟩ else none

theorem Status.hit_eq {a : Status D} {c : Action D} {u i : Fin D}
    (hu : a.threshold = u.val) (hle : u ≤ i) (hi : a.index = i)
    (hv : (a.act c).threshold = i.val + 1) :
    a.hit c = some (u,successor i) := by
  have ha : a.point = .available u := by
    unfold point
    rw [dite_eq_left (show a.threshold ≤ a.index.val by rw [hu,hi]; exact hle)]
    exact congrArg Point.available (Fin.ext hu)
  have he : a.next c = successor i := by
    simp [Status.next,hv,successor]
  rw [hit,ha]
  simp only [he,hi]
  unfold successor
  split
  · simp
  · rename_i h
    have e : i.val + 1 = D := by omega
    simp [e]

variable [LinearOrder A] [Fintype A]

/-- Every useful atom has the same source label as a chosen witness in
the used gap, and is counted in the old-index width. -/
theorem Selection.hit {R : Row A} (Q : Selection R ℚ D)
    {a : A → Status D} (h : (R.grid D).Coherent a)
    {u i : Fin D} {s : Finset A} (hu : Q.Used a i s)
    {x y : A} (hx : x ∈ s) (hy : y ∈ s) (ht : (a x).threshold ≤ i.val)
    (he : (a y).threshold = u.val) (hle : u ≤ i) (z : Fin (Draw.samples D)) :
    (a x).hit (some (Q.mask.cutoff x,z)) = some (u,successor i) := by
  have eq := h.sync i x y (Q.same_parent hu.1 hx hy) ht
    (by rw [he]; exact hle)
  apply Status.hit_eq (by rw [eq,he]) hle (Q.shared_status h hu hx ht)
  exact congrArg Status.threshold (Q.freeze h hu hx ht z)

namespace Measurement

variable {mass : A → ℚ} (b : Measurement A X T D)
  (a : A → Status D) (F : Family A ℚ I B mass)

/-- Data for a single pair of thresholds and slot. The geometric bounds
apply separately at each gap. A terminal pair does not need a deposit. -/
structure Physical (S : ℕ) (u : Fin D) (v : Option (Fin D)) (t : T) : Prop where
  demand : b.demand u v t = F.demand
  omitted : b.omitted u v t = F.waste
  overhang : b.overhang u v t = F.overhang
  residual : F.waste ≤ Scales.error S
  nonneg : ∀ g ∈ F.gaps, ∀ i ∈ F.jobs g, 0 ≤ F.height i
  sizes : ∀ g ∈ F.gaps, ∃ i : Fin D, u ≤ i ∧ successor i = v ∧
    Scales.lower S i.val ≤ width mass (F.gap g) ∧
    width mass (F.gap g) ≤ Scales.upper S i.val ∧
    width mass (F.left g) ≤ Scales.w S (i.val+2) ∧
    width mass (F.right g) ≤ Scales.w S (i.val+2)
  counted : ∀ g ∈ F.gaps, ∀ r ∈ F.useful g,
    (a r).hit (b.action r) = some (u,v) ∧ (v = none ∨ (b.deposit r).isSome)

variable {b a F} {u : Fin D} {v : Option (Fin D)} {t : T}

omit [Fintype A] in
theorem Physical.height (h : b.Physical a F S u v t) (hs : 8 ≤ S)
    (hw : ∀ r, 0 ≤ mass r) {g : B} (hg : g ∈ F.gaps) {j : I} (hj : j ∈ F.jobs g) :
    F.height j ≤ Scales.β S * Scales.w S u.val := by
  obtain ⟨i,hu,_,_,hp,hl,hr⟩ := h.sizes g hg
  exact Scales.size hs hw hu (F.guarded g hg) (F.convex g hg j hj)
    (F.touch g hg j hj) (F.avoid g hg j hj) (F.fits g hg j hj) hp hl hr

theorem Physical.overhang_bound (h : b.Physical a F S u v t) (hs : 8 ≤ S)
    (hw : ∀ r, 0 ≤ mass r) (h₁ : ∑ r, mass r ≤ 1) : b.overhang u v t ≤ Scales.error S := by
  rw [h.overhang]
  have he : 0 ≤ Scales.error S := by unfold Scales.error; positivity
  apply F.overhang_le hw h₁ he
  intro g hg
  obtain ⟨i,_,_,hlo,_,hl,hr⟩ := h.sizes g hg
  apply (add_le_add hl hr).trans
  rw [← two_mul]
  exact (Scales.overhang hs i.val).trans (mul_le_mul_of_nonneg_left hlo he)

variable [DecidableEq X]

theorem Physical.freed (h : b.Physical a F S u v t) (hw : ∀ r, 0 ≤ mass r) :
    F.freed ≤ (b.sample a mass).useful u v t := by
  have hdis : Set.PairwiseDisjoint (↑F.gaps) F.useful := by
    intro i hi j hj hij
    exact Disjoint.mono (F.useful_sub i hi) (F.useful_sub j hj) (F.disjoint hi hj hij)
  simp only [Family.freed,width,sample]
  rw [← sum_biUnion hdis, ← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg _ (fun r _ _ => hw r)
  intro r hr
  obtain ⟨g,hg,hx⟩ := mem_biUnion.mp hr
  exact mem_filter.mpr ⟨mem_univ _,h.counted g hg r hx⟩

/-- All per-pair checks reduce to disjoint envelope families, their
unusable width, and the placement of deposited atoms. -/
theorem geometry_of_physical (hs : 8 ≤ S)
    (hw : ∀ r, 0 ≤ mass r) (h₁ : ∑ r, mass r ≤ 1)
    {index : X → ℕ} {free : X → A → Bool}
    (hf : ∀ r x, b.deposit r = some x → free x r)
    (hi : ∀ r x, b.deposit r = some x → index x = (a r).index.val + 1)
    (F : Fin D → Option (Fin D) → T → Family A ℚ I B mass)
    (h : ∀ u v t, b.Physical a (F u v t) S u v t) : b.Geometry a mass S index free where
  free_atom := hf
  grid := hi
  demand_nn u v t := by
    rw [(h u v t).demand]
    exact sum_nonneg fun g hg => sum_nonneg fun j hj => (h u v t).nonneg g hg j hj
  parts u v t := by
    have p := h u v t
    rw [p.demand,p.omitted,p.overhang]
    exact ((F u v t).parts hw).trans (add_le_add (add_le_add (p.freed hw) le_rfl) le_rfl)
  omitted u v t := by
    rw [(h u v t).omitted]
    exact (h u v t).residual
  overhang u v t := (h u v t).overhang_bound hs hw h₁

end Measurement

end DSA.Reserve
