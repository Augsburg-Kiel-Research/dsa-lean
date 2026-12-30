/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepSeatScale
public import DSA.SweepBoxes

@[expose] public section

/-!
# Grouping after restoration

A cell is available at a slot when a restored tiny request has
positive mass there. Overflow is always available. Thus the grouping
and integral rounding steps preserve every geometric restriction on
the flexible individuals and on any other unchanged reservations.
-/

namespace DSA.Parameters.Trial
open Finset DSA.Time DSA.Sweep.Seats DSA.Box.Availability

variable {ι δ γ : Type} [Fintype ι] {X : Instance ι} {D m : ℕ} {H : ℚ}
    (T : Trial X D H) (R : Node ι)

def tinyJobs := R.jobs.filter fun i => T.rounded.height i ≤ tiny D
def individuals := R.jobs.filter fun i => ¬T.rounded.height i ≤ tiny D

def tinyFamily : Instance ↥(T.tinyJobs R) where
  start i := T.rounded.start i
  stop i := T.rounded.stop i
  height i := T.rounded.height i
  valid i := T.rounded.valid i
  pos i := T.rounded.pos i

variable (cell : Fin m ↪ δ) (o : Fin m) (z : ι → δ → ℚ)

def available (d : Fin m) (t : ℚ) : Prop :=
  d = o ∨ ∃ i ∈ T.tinyJobs R, T.rounded.Active i t ∧ 0 < z i (cell d)

/-- Shared destinations are the only options for tiny requests. -/
def sharedOnly (D : ℕ) (cell : Fin m ↪ δ) (legal : ℚ → δ → Prop) : Prop :=
  ∀ h j, 0 < h → h ≤ tiny D → legal h j → j ∈ Set.range cell

variable {T R cell o z} {g : Ranked ι → δ} {legal : ℚ → δ → Prop} {ok : δ → δ → Prop}
    [Fintype δ] [DecidableEq δ]

theorem NominalPlacement.allocation (hz : T.NominalPlacement R g legal ok (cell o) z)
    (hc : sharedOnly D cell legal) :
    Allocation (T.tinyFamily R) (T.available R cell o z) (fun i d => z i (cell d)) where
  pos i d := hz.nonneg _ _
  total := by
    intro i
    refine (Fintype.sum_of_injective cell cell.injective _ (z i) ?_ (fun _ => rfl)).trans (hz.total i)
    intro j hj
    by_contra hn
    obtain ⟨hi,hh⟩ := mem_filter.mp i.property
    exact hj (hc _ _ (T.rounded.pos i) hh
      (hz.eligible i hi j (lt_of_le_of_ne (hz.nonneg i j) (Ne.symm hn))))
  allowed i d hn t ht :=
    Or.inr ⟨i,i.property,ht,lt_of_le_of_ne (hz.nonneg i (cell d)) (Ne.symm hn)⟩

omit [Fintype δ] [DecidableEq δ] in
theorem tiny_load (T : Trial X D H) (R : Node ι) (w : ι → ℚ) (t : ℚ) :
    Box.Availability.load (T.tinyFamily R) (fun i => w i) t =
    ∑ i ∈ active T.rounded (T.tinyJobs R) t, w i := by
  rw [active,sum_filter,Finset.sum_subtype (T.tinyJobs R) (fun i => Iff.rfl)]
  rfl

theorem NominalPlacement.individuals (hz : T.NominalPlacement R g legal ok (cell o) z) :
    ∃ x : ι → δ, ∀ i ∈ T.individuals R, ∀ j,
      z i j = if x i = j then T.rounded.height i else 0 := by
  classical
  have he (i : ι) : ∃ k, i ∈ T.individuals R → ∀ j,
      z i j = if k = j then T.rounded.height i else 0 := by
    by_cases hi : i ∈ T.individuals R
    · obtain ⟨k,hk⟩ := hz.single i (not_le.mp (mem_filter.mp hi).2)
      exact ⟨k,fun _ => hk⟩
    · exact ⟨cell o,fun h => (hi h).elim⟩
  exact ⟨fun i => (he i).choose,fun i => (he i).choose_spec⟩

variable {x : ι → δ}

omit [Fintype δ] in
theorem split_load
    (hx : ∀ i ∈ T.individuals R, ∀ j, z i j = if x i = j then T.rounded.height i else 0)
    (j : δ) (t : ℚ) :
    (∑ i ∈ active T.rounded (T.individuals R) t, if x i = j then T.rounded.height i else 0) +
    Box.Availability.load (T.tinyFamily R) (fun i => z i j) t =
    ∑ i ∈ active T.rounded R.jobs t, z i j := by
  rw [tiny_load T R (fun i => z i j)]
  have he : (∑ i ∈ active T.rounded (T.individuals R) t,
      if x i = j then T.rounded.height i else 0) =
      ∑ i ∈ active T.rounded (T.individuals R) t, z i j :=
    sum_congr rfl fun i hi => (hx i (mem_filter.mp hi).1 j).symm
  rw [he,add_comm]
  unfold active
  simp only [sum_filter (fun i => T.rounded.Active i t)]
  exact sum_filter_add_sum_filter_not R.jobs (fun i => T.rounded.height i ≤ tiny D) _

variable {t : ℚ} {d : Fin m} {j l : δ}

/-- A location is still occupied by the ranked comparison, or is overflow. -/
def suppliedBy (T : Trial X D H) (R : Node ι) (g : Ranked ι → δ)
    (cell : Fin m ↪ δ) (o : Fin m) (t : ℚ) (j : δ) : Prop :=
  j = cell o ∨ ∃ q ∈ T.rankedAt R t, g q = j

theorem NominalPlacement.available_trace (hz : T.NominalPlacement R g legal ok (cell o) z)
    (ht : t ∈ R.times) (hd : T.available R cell o z d t) :
    T.suppliedBy R g cell o t (cell d) := by
  by_cases hn : cell d = cell o
  · exact Or.inl hn
  rcases hd with rfl | ⟨i,hi,ha,hj⟩
  · exact (hn rfl).elim
  · exact Or.inr (hz.trace i (mem_filter.mp hi).1 _ hj hn _ ht ha)

omit [Fintype δ] [DecidableEq δ] in
theorem RankedPlacement.preserve (h : T.RankedPlacement R g legal ok (cell o))
    (ht : t ∈ R.times) (hj : T.suppliedBy R g cell o t j) (hl : T.suppliedBy R g cell o t l)
    (hs : j = l → ok j l) : ok j l := by
  rcases hj with rfl | ⟨q,hq,rfl⟩
  · exact h.free_left _
  rcases hl with rfl | ⟨r,hr,rfl⟩
  · exact h.free_right _
  rcases eq_or_ne q r with rfl | hn
  · exact hs rfl
  · exact h.compatible t ht q hq r hr hn

/-- Error after grouping and rounding. I bounds inactive mass and P bounds
the simultaneous shortfall of box heights. -/
def boxError {m : ℕ} (o d : Fin m) (B I P : ℚ) :=
  I + (if d = o then P + m*(2*I) else 0) + (1 + (m:ℚ))*B

variable [Fintype γ]

structure FlexibleObjects (T : Trial X D H) (R : Node ι) (g : Ranked ι → δ)
    (legal : ℚ → δ → Prop) (ok : δ → δ → Prop) (cell : Fin m ↪ δ) (o : Fin m)
    (Y : Instance γ) (B : ℚ) (loss : Fin m → ℚ) (x : ι → δ) (f : γ → Fin m) : Prop where
  eligible : ∀ i ∈ T.individuals R, legal (T.rounded.height i) (x i)
  individual_trace : ∀ t ∈ R.times, ∀ i ∈ active T.rounded (T.individuals R) t,
    T.suppliedBy R g cell o t (x i)
  box_trace : ∀ t ∈ R.times, ∀ b, Y.Active b t → T.suppliedBy R g cell o t (cell (f b))
  pair : ∀ t ∈ R.times, ∀ i ∈ active T.rounded (T.individuals R) t,
    ∀ k ∈ active T.rounded (T.individuals R) t, i ≠ k → ok (x i) (x k)
  mixed : ∀ t ∈ R.times, ∀ i ∈ active T.rounded (T.individuals R) t, ∀ b, Y.Active b t →
    ok (x i) (cell (f b)) ∧ ok (cell (f b)) (x i)
  boxes : ∀ t ∈ R.times, ∀ b, Y.Active b t → ∀ c, Y.Active c t → ok (cell (f b)) (cell (f c))
  budget : ∀ t ∈ R.times, ∀ d,
    (∑ i ∈ active T.rounded (T.individuals R) t, if x i = cell d then T.rounded.height i else 0) +
      Box.Availability.load Y (fun b => if f b = d then B else 0) t ≤
      (∑ q ∈ T.rankedAt R t, if g q = cell d then T.rounded.height q.label else 0) +
      (if o = d then 5/(2*D:ℚ) else 0) + loss d

variable [DecidableEq γ] {Y : Instance γ} {B I P : ℚ} {σ : ↥(T.tinyJobs R) → γ}

/-- Input required from the grouping construction, before rounding. -/
def Transfer (X : Instance ι) (Y : Instance γ) (o : Fin m) (cost : Fin m → ℚ) : Prop :=
  ∀ (L : Fin m → ℚ → Prop) (a : ι → Fin m → ℚ), Allocation X L a → (∀ t, L o t) →
    ∃ b, Allocation Y L b ∧ ∀ d t,
      Box.Availability.load Y (fun j => b j d) t ≤
      Box.Availability.load X (fun i => a i d) t + cost d

theorem RankedPlacement.group_transfer {cost : Fin m → ℚ} (h : T.RankedPlacement R g legal ok (cell o))
    (starts : ∀ i ∈ R.jobs, X.start i ∈ R.times)
    (hc : sharedOnly D cell legal) (hs : ∀ d, ok (cell d) (cell d))
    (he : Transfer (T.tinyFamily R) Y o cost) (hB : 0 < B) (hu : ∀ b, Y.height b = B) :
    ∃ x f, T.FlexibleObjects R g legal ok cell o Y B (fun d => cost d + (1+(m:ℚ))*B) x f := by
  obtain ⟨z,hz⟩ := h.restore starts
  obtain ⟨x,hx⟩ := hz.individuals
  obtain ⟨w,hw,hload⟩ := he _ _ (hz.allocation hc) (fun t => Or.inl rfl)
  obtain ⟨f,hf,hround⟩ := hw.round_boxes hB hu
  have pos (i : ι) (hi : i ∈ T.individuals R) : 0 < z i (x i) := by
    rw [hx i hi,ite_eq_left rfl]
    exact T.rounded.pos i
  have orig (t : ℚ) (i : ι) (hi : i ∈ active T.rounded (T.individuals R) t) :
      i ∈ active T.rounded R.jobs t :=
    mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
  have indiv (t : ℚ) (ht : t ∈ R.times) (i : ι) (hi : i ∈ active T.rounded (T.individuals R) t) :
      T.suppliedBy R g cell o t (x i) := by
    by_cases hn : x i = cell o
    · exact Or.inl hn
    · exact Or.inr (hz.trace i (mem_filter.mp (orig t i hi)).1 _ (pos i (mem_filter.mp hi).1)
        hn _ ht (mem_filter.mp hi).2)
  have box (t : ℚ) (ht : t ∈ R.times) (b : γ) (ha : Y.Active b t) :
      T.suppliedBy R g cell o t (cell (f b)) := hz.available_trace ht (hf b t ha)
  refine ⟨x,f,fun i hi => hz.eligible i (mem_filter.mp hi).1 _ (pos i hi),indiv,box,?_,?_,?_,?_⟩
  · intro t ht i hi k hk hne
    exact hz.compatible t ht i (orig _ _ hi) k (orig _ _ hk) hne _ _
      (pos i (mem_filter.mp hi).1) (pos k (mem_filter.mp hk).1)
  · intro t ht i hi b ha
    exact ⟨h.preserve ht (indiv _ ht i hi) (box _ ht b ha) (fun e => e.symm ▸ hs (f b)),
      h.preserve ht (box _ ht b ha) (indiv _ ht i hi) (fun e => e ▸ hs (f b))⟩
  · intro t ht b ha c hb
    exact h.preserve ht (box _ ht b ha) (box _ ht c hb) (fun e => e ▸ hs (f b))
  · intro t ht d
    have hu := hz.budget _ ht (cell d)
    simp only [← split_load hx,cell.injective.eq_iff] at hu
    have hv := (abs_le.mp (hround d t)).2
    rw [Fintype.card_fin] at hv
    linarith [hload d t]

theorem RankedPlacement.group (h : T.RankedPlacement R g legal ok (cell o))
    (starts : ∀ i ∈ R.jobs, X.start i ∈ R.times)
    (hc : sharedOnly D cell legal) (hs : ∀ d, ok (cell d) (cell d))
    (he : Errors (T.tinyFamily R) Y σ I P) (hB : 0 < B) (hu : ∀ b, Y.height b = B) :
    ∃ x f, T.FlexibleObjects R g legal ok cell o Y B (fun d => boxError o d B I P) x f := by
  refine h.group_transfer (cost := fun d => I + (if d = o then P + m*(2*I) else 0))
    starts hc hs ?_ hB hu
  intro L a ha ho
  obtain ⟨b,hb,hb'⟩ := he.transfer ha ho
  exact ⟨b,hb,fun d t => by simpa [add_assoc] using hb' d t⟩

end DSA.Parameters.Trial
