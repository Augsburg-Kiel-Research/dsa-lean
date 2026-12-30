/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepRestore

@[expose] public section

/-!
# Seats at nodes of the marked time tree

The unit bound supplies seats on the entire real-time order represented
by rational endpoints. The variation classes bound the simultaneous
replacement charge for both large and tiny long requests.
-/

namespace DSA.Sweep.Seats

open Finset DSA.Time

variable {ι δ : Type} {X : Instance ι} {A B : Finset ι}
    {U M H : Finset ℚ} {α a h₀ : ℚ}

theorem long_peak (hm : Marked X A α U M) (ha : 0 < α)
    (starts : ∀ i ∈ A, X.start i ∈ U) (hb : B ⊆ A)
    (hl : ∀ i ∈ B, Long X M i) (t : ℚ) :
    ∑ i ∈ active X B t, X.height i ≤ 2*α := by
  by_cases hn : (active X B t).Nonempty
  · obtain ⟨i, hi, hmax⟩ := exists_max_image (active X B t) X.start hn
    obtain ⟨s, hu, _⟩ := hm.cover _ (starts _ (hb (mem_filter.mp hi).1))
    refine hm.long_width ha s _ ((filter_subset _ _).trans hb)
      (fun j hj => hl _ (mem_filter.mp hj).1) ?_
    intro j hj
    exact ⟨X.start i, hu, hmax _ hj,
      (mem_filter.mp hi).2.1.trans_lt (mem_filter.mp hj).2.2⟩
  · simp [not_nonempty_iff_eq_empty.mp hn, ha.le]

/-- Classify all long requests once at this node. -/
theorem layer_exists (hm : Marked X A α U M) (ha : 0 < α)
    (starts : ∀ i ∈ A, X.start i ∈ U)
    (height : ∀ i ∈ A, h₀ < X.height i → X.height i ∈ H) :
    ∃ L : Layer X (seats H (2*α)) (2*α),
      (∀ i, i ∈ L.big ↔ i ∈ A ∧ Long X M i ∧ h₀ < X.height i) ∧
      (∀ i, i ∈ L.tiny ↔ i ∈ A ∧ Long X M i ∧ X.height i ≤ h₀) := by
  classical
  let G := A.filter fun i => Long X M i ∧ h₀ < X.height i
  let T := A.filter fun i => Long X M i ∧ X.height i ≤ h₀
  have hd : Disjoint G T := by
    refine disjoint_left.mpr fun i hi hi' => ?_
    exact (mem_filter.mp hi).2.2.not_ge (mem_filter.mp hi').2.2
  have hg (i : ι) (hi : i ∈ G) : X.height i ∈ H :=
    height i (mem_filter.mp hi).1 (mem_filter.mp hi).2.2
  obtain ⟨c, hc⟩ := color X hg (long_peak hm ha starts (filter_subset _ _)
    (fun _ hi => (mem_filter.mp hi).2.1))
  have ht := long_peak (B := T) hm ha starts (filter_subset _ _)
    (fun _ hi => (mem_filter.mp hi).2.1)
  exact ⟨⟨G, T, hd, c, hc, ht⟩, fun _ => mem_filter, fun _ => mem_filter⟩

theorem layer_variation {S : Finset Seat} {f s : ℚ} {k : ℕ}
    (L : Layer X S f) (ha : 0 < a)
    (big : ∀ i ∈ L.big, i ∈ A ∧ Long X M i)
    (tiny : ∀ i ∈ L.tiny, i ∈ A ∧ Long X M i) :
    let V := slots X A U M a s k
    varying X L.big V + varying X L.tiny V ≤ a := by
  let V := slots X A U M a s k
  have hsub (B : Finset ι) (h : ∀ i ∈ B, i ∈ A ∧ Long X M i) :
      touching X B V ⊆ longs X A U M s := by
    intro i hi
    obtain ⟨hi', t, ht, hit⟩ := mem_filter.mp hi
    obtain ⟨htU, htunit, _⟩ := (mem_slots X).mp ht
    exact (mem_longs X).mpr ⟨(h i hi').1, (h i hi').2, t, htU, htunit, hit⟩
  exact variation_bound L V _ ha
    (fun _ ht _ hu => ((mem_slots X).mp ht).2.2.2.trans ((mem_slots X).mp hu).2.2.2.symm)
    (hsub _ big) (hsub _ tiny)

end DSA.Sweep.Seats
