/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinGroups
public import DSA.BatchBenchmark

@[expose] public section

/-!
# Joining small requests in a batch comparison

For each rectangle and for overflow, sum all portions assigned to the
constituents of a joined request. Conversely, split every portion in
proportion to height. Lifetimes agree on each fiber, so both operations
preserve the load of every destination at every time.
-/

namespace DSA.Join.Formed
open Finset Batch
open scoped Classical

variable {ι κ ρ : Type} [Fintype ι] [Fintype κ] {X : Instance ι} {Y : Instance κ}
    {f : ι → κ} {p : Params} {W H Z : ℝ} (h : Formed X Y f) (small : Limited X Y f p.u)

/-- Combining all portions of a given destination, including overflow. -/
noncomputable def collect (f : ι → κ) (w : ι → Option ρ → ℝ) (j : κ) (r : Option ρ) :=
  ∑ i ∈ fiber f j, w i r

/-- Each constituent receives the same fraction of its height. -/
noncomputable def divide (X : Instance ι) (Y : Instance κ) (f : ι → κ)
    (w : κ → Option ρ → ℝ) (i : ι) (r : Option ρ) :=
  (X.height i : ℝ) * ((Y.height (f i) : ℝ)⁻¹ * w (f i) r)

include h in
omit [Fintype κ] in
theorem collect_divide (w : κ → Option ρ → ℝ) :
    collect f (divide X Y f w) = w := by
  funext j r
  calc
    _ = ∑ i ∈ fiber f j, (X.height i : ℝ) * ((Y.height j : ℝ)⁻¹ * w j r) := by
      exact sum_congr rfl fun i hi => by rw [divide,mem_fiber.mp hi]
    _ = _ := by
      rw [← sum_mul, ← Rat.cast_sum, ← h.mass j, mul_inv_cancel_left₀ (Y.height_pos j).ne']

include h small

theorem small_iff (i : ι) : i ∈ Batch.small p X ↔ f i ∈ Batch.small p Y := by
  simp only [Batch.small,mem_filter,mem_univ,true_and]
  constructor
  · intro hi
    rcases small i with eq|le
    · exact eq ▸ hi
    · exact le
  · exact (h.height_le i).trans

theorem atTime_collect (w : ι → Option ρ → ℝ) (r : Option ρ) (t : ℚ) :
    atTime Y (Batch.small p Y) (collect f w) r t =
    atTime X (Batch.small p X) w r t := by
  have eq (i : ι) : i ∈ Batch.active X (Batch.small p X) t ↔
      f i ∈ Batch.active Y (Batch.small p Y) t := by
    simp only [Batch.active,mem_filter,h.small_iff small,h.active]
  have he : Batch.active Y (Batch.small p Y) t =
      univ.filter (fun j => j ∈ Batch.active Y (Batch.small p Y) t) := by ext; simp
  rw [atTime, atTime, he, sum_filter, ← sum_fiberwise (Batch.active X (Batch.small p X) t) f]
  refine sum_congr rfl ?_
  intro j _
  split
  · rename_i hj
    have same : (Batch.active X (Batch.small p X) t).filter (fun i => f i = j) = fiber f j := by
      ext i
      rw [mem_filter,mem_fiber,eq]
      exact ⟨And.right,fun e => ⟨e.symm ▸ hj,e⟩⟩
    rw [same]
    rfl
  · rename_i hj
    symm
    apply sum_eq_zero
    intro i hi
    obtain ⟨ai,e⟩ := mem_filter.mp hi
    exact (hj (e ▸ (eq i).mp ai)).elim

theorem atTime_divide (w : κ → Option ρ → ℝ) (r : Option ρ) (t : ℚ) :
    atTime X (Batch.small p X) (divide X Y f w) r t =
    atTime Y (Batch.small p Y) w r t := by
  rw [← h.atTime_collect small, h.collect_divide]

omit h [Fintype ι] in
theorem big_height {i : ι} (hi : f i ∉ Batch.small p Y) : X.height i = Y.height (f i) :=
  (small i).resolve_right (fun hs => hi (mem_filter.mpr ⟨mem_univ _,hs⟩))

theorem big_unique {i j : ι} (hi : f i ∉ Batch.small p Y) (eq : f i = f j) : i = j := by
  by_contra ne
  have rest : 0 < ∑ k ∈ (fiber f (f i)).erase i, X.height k :=
    sum_pos (fun k _ => X.pos k) ⟨j,mem_erase.mpr ⟨Ne.symm ne,mem_fiber.mpr eq.symm⟩⟩
  have taller := lt_add_of_pos_left (X.height i) rest
  rw [sum_erase_add _ _ (mem_fiber.mpr rfl), ← h.mass] at taller
  exact taller.ne (big_height small hi)

variable [Fintype ρ] {windows : ρ → Window}

theorem portions_collect {w : ι → Option ρ → ℝ}
    (hw : Portions X (Batch.small p X) windows w) :
    Portions Y (Batch.small p Y) windows (collect f w) := by
  have sub (j : κ) (hj : j ∈ Batch.small p Y) (i : ι) (hi : i ∈ fiber f j) :
      i ∈ Batch.small p X := (h.small_iff small i).mpr ((mem_fiber.mp hi).symm ▸ hj)
  refine ⟨fun j hj r => sum_nonneg (fun i hi => hw.nonneg i (sub j hj i hi) r), ?_, ?_⟩
  · intro j hj
    unfold collect
    rw [sum_comm,h.mass j,Rat.cast_sum]
    exact sum_congr rfl fun i hi => hw.sum i (sub j hj i hi)
  · intro j hj r hp
    by_contra hn
    refine (not_lt_of_ge (sum_nonpos ?_)) hp
    intro i hi
    by_contra! hpos
    have he := hw.allowed i (sub j hj i hi) r hpos
    apply hn
    rw [Contains, ← mem_fiber.mp hi,h.start,h.stop]
    exact he

theorem portions_divide {w : κ → Option ρ → ℝ}
    (hw : Portions Y (Batch.small p Y) windows w) :
    Portions X (Batch.small p X) windows (divide X Y f w) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi r
    exact mul_nonneg (X.height_pos i).le (mul_nonneg (inv_nonneg.mpr (Y.height_pos _).le)
      (hw.nonneg _ ((h.small_iff small i).mp hi) r))
  · intro i hi
    unfold divide
    rw [← mul_sum,← mul_sum,hw.sum _ ((h.small_iff small i).mp hi),
      inv_mul_cancel₀ (Y.height_pos _).ne',mul_one]
  · intro i hi r hp
    have pos : 0 < w (f i) (some r) := by
      by_contra! he
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (X.height_pos i).le
        (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Y.height_pos _).le) he))) hp
    have he := hw.allowed _ ((h.small_iff small i).mp hi) r pos
    rw [Contains,h.start,h.stop] at he
    exact he

/-- Keep each rectangle and every individual address of a large request.
A large request has a single constituent, with its original height. -/
noncomputable def joined (C : Comparison X (Batch.small p X) W H Z ρ) :
    Comparison Y (Batch.small p Y) W H Z ρ := by
  let g := Function.surjInv h.onto
  have inv (j : κ) : f (g j) = j := Function.surjInv_eq h.onto j
  have large (j : κ) (hj : j ∉ Batch.small p Y) : g j ∉ Batch.small p X := by
    rwa [h.small_iff small,inv]
  have same (j : κ) (hj : j ∉ Batch.small p Y) : X.height (g j) = Y.height j :=
    (big_height (i := g j) small (by rwa [inv])).trans (congrArg Y.height (inv j))
  refine {
    height := C.height
    cost := C.cost
    windows := C.windows
    width := C.width
    start := C.start
    wide := C.wide
    valid := C.valid
    apart := C.apart
    address := fun j => C.address (g j)
    bounds := ?_
    big := ?_
    free := ?_
    share := collect f C.share
    portions := h.portions_collect small C.portions
    rooms := fun r t => (h.atTime_collect small C.share (some r) t).trans_le (C.rooms r t)
    extra := fun t => (h.atTime_collect small C.share none t).trans_le (C.extra t)
  }
  · intro j hj
    rw [← same j hj]
    exact C.bounds _ (large j hj)
  · intro i hi j hj ne meet
    rw [← same i hi, ← same j hj]
    refine C.big _ (large i hi) _ (large j hj) ?_ ?_
    · exact fun eq => ne ((inv i).symm.trans ((congrArg f eq).trans (inv j)))
    · rwa [Instance.Meet, ← h.start, ← h.start, ← h.stop, ← h.stop, inv, inv]
  · intro j hj r t active live
    rw [← same j hj]
    exact C.free _ (large j hj) r t ((h.active _ _).mp (by rwa [inv])) live

/-- Proportional division preserves the same comparison on the split input. -/
noncomputable def divided (C : Comparison Y (Batch.small p Y) W H Z ρ) :
    Comparison X (Batch.small p X) W H Z ρ := by
  have large (i : ι) (hi : i ∉ Batch.small p X) : f i ∉ Batch.small p Y :=
    fun h' => hi ((h.small_iff small i).mpr h')
  refine {
    height := C.height
    cost := C.cost
    windows := C.windows
    width := C.width
    start := C.start
    wide := C.wide
    valid := C.valid
    apart := C.apart
    address := fun i => C.address (f i)
    bounds := ?_
    big := ?_
    free := ?_
    share := divide X Y f C.share
    portions := h.portions_divide small C.portions
    rooms := fun r t => (h.atTime_divide small C.share (some r) t).trans_le (C.rooms r t)
    extra := fun t => (h.atTime_divide small C.share none t).trans_le (C.extra t)
  }
  · intro i hi
    rw [big_height small (large i hi)]
    exact C.bounds _ (large i hi)
  · intro i hi j hj ne meet
    rw [big_height small (large i hi),big_height small (large j hj)]
    refine C.big _ (large i hi) _ (large j hj) (fun eq => ne (h.big_unique small (large i hi) eq)) ?_
    rwa [Instance.Meet,h.start,h.start,h.stop,h.stop]
  · intro i hi r t active live
    rw [big_height small (large i hi)]
    exact C.free _ (large i hi) r t ((h.active _ _).mpr active) live

/-- The full sets of attainable costs coincide, without assuming that
either benchmark is attained. -/
theorem values_eq : Batch.values p X = Batch.values p Y := by
  ext v
  constructor
  · rintro ⟨H,Z,ρ,I,⟨C⟩,eq⟩
    exact ⟨H,Z,ρ,I,⟨h.joined small C⟩,eq⟩
  · rintro ⟨H,Z,ρ,I,⟨C⟩,eq⟩
    exact ⟨H,Z,ρ,I,⟨h.divided small C⟩,eq⟩

theorem benchmark_eq : Batch.benchmark p X = Batch.benchmark p Y :=
  congrArg sInf (h.values_eq small)

end DSA.Join.Formed
