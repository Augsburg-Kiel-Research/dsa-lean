/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReductionLoad

@[expose] public section

/-!
# Compatibility of the peak boxes in the trial

Individuals use their nominal trial heights. Each box uses its own
height in trial units. Scaling back to peak units therefore provides at
least the height of every object of the reduction.
-/

namespace DSA.Reduction
open Finset Parameters Parameters.Trial Address Sweep.Seats Time
open scoped Classical

variable {ι γ : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {g : Ranked ι → Choice D} {a x : ι → Choice D}
    {z : ι → Choice D → ℚ} {Y : Instance γ} {i j : ι} {t : ℚ}

def scaled (T : Trial X D H) (Y : Instance γ) : Instance (Labels X D γ) :=
  Box.combine (Box.Ordinary.restrictTo T.rounded (rest X D))
    (Y.resize (fun b => Y.height b / scale D H) (fun b => div_pos (Y.pos b) T.scale_pos))

noncomputable def location (T : Trial X D H) (a x : ι → Choice D) (f : γ → Dest D) :
    Labels X D γ → Choice D :=
  Sum.elim (fun i => selected T a x i) (fun b => shared D (f b))

theorem back (T : Trial X D H) (Y : Instance γ) :
    Sweep.Expansion (objects X D Y) (scaled T Y) (scale D H) id (fun _ => 0) := by
  refine ⟨T.scale_pos.le,?_,?_,fun _ _ hn _ he => (hn he).elim⟩
  · rintro (i|b) t ha <;> exact ha
  · rintro (i|b) <;> rw [zero_add]
    · exact ⟨le_rfl,(div_le_iff₀' T.scale_pos).mp (T.nominal_bounds i).1⟩
    · exact ⟨le_rfl,(mul_div_cancel₀ _ T.scale_pos.ne').ge⟩

abbrev Traced (T : Trial X D H) (g : Ranked ι → Choice D) (t : ℚ) (c : Choice D) :=
  T.suppliedBy T.root g (shared D) (out D) t c

theorem selected_traced (hp : Plan T g z) (hx : Chosen T z x)
    (ht : t ∈ T.root.times) (hi : i ∈ T.root.jobs) (ha : X.Active i t) :
    Traced T g t (x i) := by
  by_cases ho : x i = shared D (out D)
  · exact Or.inl ho
  exact Or.inr (hp.trace i hi _ (hx.1 i hi) ho t ht ha)

theorem selected_pair (hg : T.GridPlacement g a) (hp : Plan T g z) (hx : Chosen T z x)
    (ht : t ∈ T.root.times) (hn : i ≠ j) (hi : X.Active i t) (hj : X.Active j t) :
    ok (selected T a x i) (selected T a x j) := by
  unfold selected
  split_ifs with h₁ h₂ h₂
  · exact hp.compatible t ht i (mem_filter.mpr ⟨h₁,hi⟩) j (mem_filter.mpr ⟨h₂,hj⟩)
      hn _ _ (hx.1 i h₁) (hx.1 j h₂)
  · exact ok_symm (hg.large_supplied ht h₂ hj (selected_traced hp hx ht h₁ hi))
  · exact hg.large_supplied ht h₁ hi (selected_traced hp hx ht h₂ hj)
  · exact hg.large_pair t ht i h₁ j h₂ hn hi hj

variable [Fintype γ] {f : γ → Dest D}

theorem location_legal (hc : Box.Compressed X (tau D) (small X D) Y)
    (hg : T.GridPlacement g a) (hh : 1 ≤ H) (hp : Plan T g z) (hx : Chosen T z x)
    (f : γ → Dest D) : ∀ i, legal ((scaled T Y).height i) (location T a x f i) := by
  rintro (i|b)
  · change legal (T.rounded.height i) (selected T a x i)
    unfold selected
    split
    · rename_i hi
      exact hp.eligible i hi _ (hx.1 i hi)
    · exact hg.large i (by assumption)
  · change legal (Y.height b / scale D H) (shared D (f b))
    exact shared_box T.large ((div_le_self (Y.pos b).le
      (hh.trans (scale_ge D T.positive.le))).trans_eq (hc.height b)) _

theorem location_compat (hg : T.GridPlacement g a) (hp : Plan T g z)
    (hx : Chosen T z x) (hf : Routed T z Y f) (ht : t ∈ T.root.times) :
    ∀ i j, i ≠ j → (scaled T Y).Active i t → (scaled T Y).Active j t →
      ok (location T a x f i) (location T a x f j) := by
  have box (b : γ) (ha : Y.Active b t) : Traced T g t (shared D (f b)) :=
    hp.available_trace ht (hf.1 b t ha)
  have both (i : ι) (b : γ) (hi : X.Active i t) (hb : Y.Active b t) :
      ok (selected T a x i) (shared D (f b)) := by
    unfold selected
    split
    · rename_i hm
      exact hg.placement.preserve ht (selected_traced hp hx ht hm hi) (box b hb)
        (fun e => e.symm ▸ ok_cell D (f b))
    · exact hg.large_supplied ht (by assumption) hi (box b hb)
  rintro (i|b) (j|c) hn hi hj
  · exact selected_pair hg hp hx ht
      (fun he => hn (congrArg Sum.inl (Subtype.ext he))) hi hj
  · exact both i c hi hj
  · exact ok_symm (both j b hj hi)
  · exact hg.placement.preserve ht (box b hi) (box c hj) (fun e => e ▸ ok_cell D (f b))

end DSA.Reduction
