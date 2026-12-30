/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.DrawSource

@[expose] public section

/-!
# Detecting an intermediate band at a fresh draw

Minimize the level over the envelope, taking a frozen point at its
frozen index and an available point at its threshold. If no coarsest
point is frozen, the minimum is attained at an available point.
Including the other cases in the test only increases its charge.
-/

namespace DSA.Parameters.Trial
open Address Time Finset Reserve Scales

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {y : ι → ℚ} {t : ℚ} {q : Ranked ι} {a : T.State y}
    {i : ι} {j : Fin D}

def forbidden (T : Trial X D H) (i : ι) (j : Fin D) :=
  β (base D) * w (base D) (j.val+1) < T.rounded.height i ∧
    T.rounded.height i < band (base D) (j.val+1)

instance (T : Trial X D H) (i : ι) (j : Fin D) : Decidable (T.forbidden i j) := by
  unfold forbidden
  infer_instance

theorem forbidden_unique (T : Trial X D H) (i : ι) (j k : Fin D)
    (hj : T.forbidden i j) (hk : T.forbidden i k) : j = k := by
  have hh := base_large T.large
  have hd := T.large
  have hs : 8 ≤ base D := by omega
  rcases lt_trichotomy j k with h | h | h
  · exact (hj.1.not_ge (hk.2.le.trans (bands hs (Nat.succ_lt_succ h)))).elim
  · exact h
  · exact (hk.1.not_ge (hj.2.le.trans (bands hs (Nat.succ_lt_succ h)))).elim

def FrozenBand (T : Trial X D H) (y : ι → ℚ) (a : T.State y) (i : ι) : Prop :=
  ∃ j, T.coarsest y a i j ∧ T.forbidden i j ∧
    ∃ x ∈ T.strip y i, (a.value x).index = j ∧ (a.value x).frozen

namespace Witness
variable (h : T.Witness y) (z : Coins ι D)

noncomputable def minLevel (a : T.State y) (i : ι) :=
  ((T.strip y i).image fun x => (a.value x).point.level).min'
    ((h.nonempty_strip i).image _)

theorem minLevel_le {x : T.Atom y} (hx : x ∈ T.strip y i) :
    h.minLevel a i ≤ (a.value x).point.level := min'_le _ _ (mem_image_of_mem _ hx)

theorem minLevel_attained (a : T.State y) (i : ι) :
    ∃ x ∈ T.strip y i, (a.value x).point.level = h.minLevel a i :=
  mem_image.mp (min'_mem _ _)

theorem minLevel_eq {b : T.State y} (he : ∀ x ∈ T.strip y i, (a.value x).point = (b.value x).point) :
    h.minLevel a i = h.minLevel b i := by
  obtain ⟨x,hx,h₁⟩ := h.minLevel_attained a i
  obtain ⟨w,hw,h₂⟩ := h.minLevel_attained b i
  apply le_antisymm
  · rw [← h₂,← he w hw]
    exact h.minLevel_le hw
  · rw [← h₁,he x hx]
    exact h.minLevel_le hx

noncomputable def homeId (i : ι) := serial D (h.home i)
noncomputable def sourceAt (t : ℚ) (q : Ranked ι) := T.lastDraw y t (h.homeId q.label) q.depth
noncomputable def beforeLevel (t : ℚ) (q : Ranked ι) :=
  h.minLevel (T.gridState y z t (q.depth+1)) q.label

theorem level_known {z z' : Coins ι D} (hk : h.kept q)
    (he : Before (h.sourceAt t q) z z') :
    h.beforeLevel z t q = h.beforeLevel z' t q :=
  h.minLevel_eq fun _ hx => point_known (h.row_atom ((h.kept_spec q).mp hk).1 hx) rfl he

theorem band_at_rank (hq : q ∈ T.rankedAt T.root t)
    (hb : T.BandAt y (finalGrid T y z t) q.label) :
    T.BandAt y (T.gridState y z t (q.depth+1)) q.label := by
  obtain ⟨j,⟨⟨x,hx,hj⟩,hmin⟩,hband⟩ := hb
  have he := agrees_rank hq y z
  exact ⟨j,⟨⟨x,hx,(he x hx).symm.trans hj⟩,fun w hw => (hmin w hw).trans_eq (he w hw)⟩,hband⟩

theorem gate (hq : q ∈ T.rankedAt T.root t) (hk : h.kept q)
    (hb : T.BandAt y (finalGrid T y z t) q.label)
    (hn : ¬T.FrozenBand y (T.gridState y z t (q.depth+1)) q.label) :
    T.forbidden q.label (Draw.draw (T.coinAt z t (h.homeId q.label) (h.sourceAt t q))
      (h.beforeLevel z t q)) := by
  let a := T.gridState y z t (q.depth+1)
  obtain ⟨j,hj,hb⟩ := band_at_rank z hq hb
  have hf : T.forbidden q.label j := hb
  have ha (x : T.Atom y) (hx : x ∈ T.strip y q.label) (he : (a.value x).index = j) :
      ¬ (a.value x).frozen := fun h => hn ⟨j,hj,hf,x,hx,he,h⟩
  obtain ⟨x,hx,he⟩ := hj.1
  obtain ⟨v,hv,hm⟩ := h.minLevel_attained a q.label
  have hmin : (a.value v).point.level ≤ (a.value x).point.level :=
    hm.le.trans (h.minLevel_le hx)
  have hv' : ¬ (a.value v).frozen := by
    intro hg
    have hh := hmin.trans (a.value x).index_le
    rw [Status.point_frozen hg,Point.level] at hh
    exact ha v hv (le_antisymm (hh.trans_eq he) (hj.2 v hv)) hg
  have hr := ((h.kept_spec q).mp hk).1
  have hdraw (w : T.Atom y) (hw : w ∈ T.strip y q.label) (hu : ¬(a.value w).frozen) :
      (a.value w).index =
        Draw.draw (T.coinAt z t (h.homeId q.label) (h.sourceAt t q)) (a.value w).point.level :=
    own_draw z (T.ranked_time hq) (h.row_atom hr hw) rfl hu
  have heq : Draw.draw (T.coinAt z t (h.homeId q.label) (h.sourceAt t q)) (h.beforeLevel z t q) = j := by
    change Draw.draw _ (h.minLevel a q.label) = j
    rw [← hm]
    apply le_antisymm
    · exact (Draw.monotone _ hmin).trans_eq ((hdraw x hx (ha x hx he)).symm.trans he)
    · exact (hj.2 v hv).trans_eq (hdraw v hv hv')
  rw [heq]
  exact hf

end Witness
end DSA.Parameters.Trial
