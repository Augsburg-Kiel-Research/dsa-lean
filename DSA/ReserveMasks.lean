/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveEnvelope

/-!
# Mask construction at a stopping period

A gap and its two complete neighboring cells must form an interval
inside a single parent cell. This ensures adjacency, including at the
row boundary since every parent is contained in a row. At each slot the
two neighboring cells must meet earlier active envelopes. A neighbor
may be guarded by different envelopes at different slots.
-/

@[expose] public section

namespace DSA.Parameters.Trial

open Finset Reserve Time

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H) (y : ι → ℚ) (d : ℕ) (P : Finset ℚ)

/-- Complete level j+1 cell containing the atom. -/
def adjacent (i : Fin D) (x : T.Atom y) :=
  (T.mesh y).fiber (i.val+2) ((T.mesh y).index (i.val+2) x)

theorem adjacent_width (i : Fin D) (x : T.Atom y) :
    Demand.width (T.mesh y).mass (T.adjacent y i x) = Scales.w (base D) (i.val+2) :=
  (T.mesh y).width_at (by omega) x

structure Neighbors (i : Fin D) (g : Finset (T.Atom y)) (l r : T.Atom y) : Prop where
  convex : interval (g ∪ T.adjacent y i l ∪ T.adjacent y i r)
  left : ∀ a ∈ T.adjacent y i l, ∀ b ∈ g, a < b
  right : ∀ a ∈ T.adjacent y i r, ∀ b ∈ g, b < a
  parent : ∀ x ∈ g ∪ T.adjacent y i l ∪ T.adjacent y i r,
    (T.mesh y).index i.val x = (T.mesh y).index i.val l
  live_left : ∀ t ∈ P, ∃ a ∈ T.adjacent y i l, T.previous y d t a
  live_right : ∀ t ∈ P, ∃ a ∈ T.adjacent y i r, T.previous y d t a

def chosen (i : Fin D) (g : Finset (T.Atom y)) : Prop :=
  (T.region y d P).Gap (i.val+2) g ∧
  (Scales.lower (base D) i.val ≤ Demand.width (T.mesh y).mass g ∧
   Demand.width (T.mesh y).mass g ≤ Scales.upper (base D) i.val) ∧
  P.Nonempty ∧ ∃ l r, T.Neighbors y d P i g l r

def selection : Selection (T.region y d P) ℚ D where
  width := (T.mesh y).mass
  nonneg x := ((T.mesh y).mass_pos x).le
  lower i := Scales.lower (base D) i.val
  upper i := Scales.upper (base D) i.val
  separate i j hj := by
    rw [hj]
    exact Scales.separate (by have := base_large T.large; have := T.large; omega) i.val
  selected := T.chosen y d P
  gap _ _ h := h.1
  limits _ _ h := h.2.1
  neighbor i g h := by
    obtain ⟨_,_,⟨t,ht⟩,l,r,h⟩ := h
    obtain ⟨z,hz,hp⟩ := h.live_left t ht
    refine ⟨l,⟨z,⟨t,ht,hp⟩,?_⟩,fun x hx =>
      h.parent x (mem_union_left _ (mem_union_left _ hx))⟩
    exact ((T.mesh y).mem_fiber.mp hz).symm

variable {T y d P} {i : Fin D} {g : Finset (T.Atom y)} {l r : T.Atom y} {t : ℚ}

theorem Neighbors.guards (h : T.Neighbors y d P i g l r) (ht : t ∈ P) :
    Demand.Guarded g (T.adjacent y i l) (T.adjacent y i r) (T.previous y d t) := by
  obtain ⟨x,hx,h₁⟩ := h.live_left t ht
  obtain ⟨z,hz,h₂⟩ := h.live_right t ht
  exact ⟨h.convex,⟨x,hx,h₁,fun a ha => (h.left x hx a ha).le⟩,
    ⟨z,hz,h₂,fun a ha => (h.right z hz a ha).le⟩⟩

theorem no_previous (h : T.chosen y d P i g) (ht : t ∈ P)
    {x : T.Atom y} (hx : x ∈ g) : ¬ T.previous y d t x :=
  fun hp => h.1.free x hx ⟨x,⟨t,ht,hp⟩,rfl⟩

theorem Witness.gap_size (h : T.Witness y) (hc : T.chosen y d P i g) (ht : t ∈ P)
    {j : ι} (hx : ∃ x ∈ T.strip y j, x ∈ g)
    (ha : ∀ x ∈ T.strip y j, ¬ T.previous y d t x)
    {u : Fin D} (hu : u ≤ i) :
    T.rounded.height j ≤ Scales.β (base D) * Scales.w (base D) u.val := by
  obtain ⟨_,⟨_,hmax⟩,_,l,r,hg⟩ := hc
  have hs : 8 ≤ base D := by have := base_large T.large; have := T.large; omega
  exact Scales.size hs (fun x => ((T.mesh y).mass_pos x).le) hu (hg.guards ht)
    (T.strip_interval y j) hx ha (h.size_le j) hmax
    (T.adjacent_width y i l).le (T.adjacent_width y i r).le

theorem Witness.transfer_size (h : T.Witness y) (hc : T.chosen y d P i g) (ht : t ∈ P)
    {q : Ranked ι} (hq : q ∈ T.rankedAt T.root t) (hd : d ≤ q.depth)
    (hx : ∃ x ∈ T.strip y q.label, x ∈ g) {u : Fin D} (hu : u ≤ i) :
    T.rounded.height q.label ≤ Scales.β (base D) * Scales.w (base D) u.val :=
  h.gap_size hc ht hx (fun _ hx => h.avoids_previous hq hd hx) hu

/-- No large envelope reaches the gap. It would have to fit between two
simultaneously active guards in the same parent cell. -/
theorem Witness.no_large (h : T.Witness y) (hc : T.chosen y d P i g) (ht : t ∈ P)
    {j : ι} (hj : j ∉ T.root.jobs) (ha : X.Active j t) :
    Disjoint (T.strip y j) g := by
  apply disjoint_left.mpr
  intro x hx hg
  have avoid (a : T.Atom y) (he : a ∈ T.strip y j) : ¬ T.previous y d t a := by
    rintro ⟨q,hq,_,hqa⟩
    obtain ⟨hm,hact⟩ := ranked_label hq
    have hne : j ≠ q.label := fun eq => hj (eq.symm ▸ hm)
    exact disjoint_left.mp (h.apart hne ha hact) he hqa
  have hh := h.gap_size hc ht ⟨x,hx,hg⟩ avoid (le_refl i)
  apply hj
  rw [T.flexible]
  have hs := Address.base_pos T.large
  have hp : (1 : ℚ) ≤ base D := by exact_mod_cast (show 1 ≤ base D from hs)
  have hb : Scales.β (base D) ≤ 1 :=
    (div_le_one (by positivity)).mpr (one_le_pow₀ hp)
  have hw := Scales.w_pos hs 0
  apply lt_of_le_of_lt (hh.trans ((mul_le_of_le_one_left
    (Scales.w_pos hs _).le hb).trans (Scales.w_anti hs (Nat.zero_le _))))
  exact lt_mul_of_one_lt_left hw (by linarith : (1 : ℚ) < 2*base D)

theorem Witness.gap_free (h : T.Witness y) (hc : T.chosen y d P i g) (ht : t ∈ P)
    {x : T.Atom y} (hx : x ∈ g) (j : Fin (D+2)) :
    T.FreePoint y t ((T.mesh y).atLevel j x) := by
  refine ⟨_,((T.mesh y).inside j x).1,((T.mesh y).inside j x).2,?_⟩
  intro k hk ha
  by_cases hl : (T.mesh y).point x < y k
  · exact Or.inl hl
  exact Or.inr (le_of_not_gt fun hr => disjoint_left.mp (h.no_large hc ht hk ha)
    ((T.mem_strip y).mpr ⟨le_of_not_gt hl,hr⟩) hx)

end DSA.Parameters.Trial
