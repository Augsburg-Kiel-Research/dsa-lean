/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxMultiSweep
public import DSA.GroupCohortRAMAuxMultiHullSpec

@[expose] public section

/-!
# Flattening explicitly indexed unit boxes

Keep one parent index and one local address for each original job.
Every active job has an active parent. This weaker property suffices
for composition, as a job meeting a second job in a different box
witnesses an overlap of their parents.
-/
namespace DSA.RAM.UnitHeap.Multi
open Box
variable {X Y Z : Instance ℕ} {n i j k b s W : ℕ}
    {xs ys zs as bs : List ℕ} {u v : ℚ} {t : ℚ}
    {f g l r row : ℕ → ℕ} {a d : ℕ → ℚ} {ps : Fast.Located ℕ}

structure Place (X Y : Instance ℕ) (xs ys : List ℕ) (u : ℚ)
    (f : ℕ → ℕ) (a : ℕ → ℚ) : Prop where
  index : ∀ i ∈ xs, f i ∈ ys
  active : ∀ i ∈ xs, ∀ t, X.Active i t → Y.Active (f i) t
  bottom : ∀ i ∈ xs, 0 ≤ a i
  top : ∀ i ∈ xs, a i + X.height i ≤ u
  sep : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → X.Meet i j → f i = f j →
    a i + X.height i ≤ a j ∨ a j + X.height j ≤ a i

theorem Place.meet (h : Place X Y xs ys u f a) (hi : i ∈ xs) (hj : j ∈ xs)
    (hm : X.Meet i j) : Y.Meet (f i) (f j) := by
  obtain ⟨t,ha,hb⟩ := X.meet_iff.mp hm
  exact Y.meet_of_active (h.active _ hi t ha) (h.active _ hj t hb)

theorem Place.move (h : Place X Y xs ys u f a) {f' : ℕ → ℕ} {a' : ℕ → ℚ}
    (hp : ∀ i, i ∈ zs ↔ i ∈ xs)
    (hf : ∀ i ∈ xs, f' i = f i) (ha : ∀ i ∈ xs, a' i = a i) :
    Place X Y zs ys u f' a' := by
  have old := fun i hi => (hp i).mp hi
  refine ⟨fun i hi => by rw [hf _ (old _ hi)];exact h.index _ (old _ hi),
    fun i hi => by rw [hf _ (old _ hi)];exact h.active _ (old _ hi),
    fun i hi => by rw [ha _ (old _ hi)];exact h.bottom _ (old _ hi),
    fun i hi => by rw [ha _ (old _ hi)];exact h.top _ (old _ hi),?_⟩
  intro i hi j hj
  rw [ha _ (old _ hi),ha _ (old _ hj),hf _ (old _ hi),hf _ (old _ hj)]
  exact h.sep _ (old _ hi) _ (old _ hj)

def above (u : ℚ) (f row : ℕ → ℕ) (a : ℕ → ℚ) (i : ℕ) :=
  row (f i)*u + a i

theorem Place.different (h : Place X Y xs ys u f a) (hu : 0 < u)
    (hi : i ∈ xs) (hj : j ∈ xs) (hr : row (f i) < row (f j)) :
    above u f row a i + X.height i ≤ above u f row a j := by
  have he : (row (f i) : ℚ)+1 ≤ row (f j) := by exact_mod_cast hr
  unfold above
  linarith [h.bottom j hj,h.top i hi,mul_le_mul_of_nonneg_right he hu.le]

theorem Place.separate (h : Place X Y xs ys u f a) (hu : 0 < u)
    (hi : i ∈ xs) (hj : j ∈ xs) (hne : i ≠ j) (hm : X.Meet i j)
    (hr : f i ≠ f j → row (f i) ≠ row (f j)) :
    above u f row a i + X.height i ≤ above u f row a j ∨
    above u f row a j + X.height j ≤ above u f row a i := by
  by_cases he : f i = f j
  · unfold above
    rw [he]
    rcases h.sep _ hi _ hj hne hm he with hs|hs
    · left;linarith
    · right;linarith
  exact (lt_or_gt_of_ne (hr he)).imp (h.different hu hi hj) (h.different hu hj hi)

theorem Place.high (h : Place X Y xs ys u f a) (hu : 0 < u)
    (hi : i ∈ xs) (hr : row (f i) < b) :
    above u f row a i + X.height i ≤ b*u := by
  have he : (row (f i) : ℚ)+1 ≤ b := by exact_mod_cast hr
  unfold above
  linarith [h.top i hi,mul_le_mul_of_nonneg_right he hu.le]

theorem Hulls.mem (h : Hulls W Y ys ps Z l r g row) (hi : i ∈ ys) :
    (i,row i) ∈ ps[g i]'(h.index _ hi) := h.member _ hi _ _ rfl

theorem Place.raise (h : Place X Y xs ys u f a) (hu : 0 < u)
    (hh : Hulls W Y ys ps Z l r g row) (hc : Fast.LocatedCorrect Y b ps) :
    Place X Z xs (List.range ps.length) (b*u) (g ∘ f) (above u f row a) := by
  refine ⟨fun i hi => List.mem_range.mpr (hh.index _ (h.index i hi)),?_,
    fun i hi => add_nonneg (mul_nonneg (Nat.cast_nonneg _) hu.le) (h.bottom i hi),?_,?_⟩
  · intro i hi t ht
    apply (hh.active _ (hh.index _ (h.index i hi)) _).mpr
    exact hull_contains Y (List.mem_map.mpr ⟨_,hh.mem (h.index i hi),rfl⟩) (h.active i hi t ht)
  · intro i hi
    have hg := hh.index _ (h.index i hi)
    exact h.high hu hi ((hc _ (List.getElem_mem hg)).1 _ (hh.mem (h.index i hi)))
  · intro i hi j hj hne hm he
    apply h.separate hu hi hj hne hm
    have hg := hh.index _ (h.index j hj)
    exact fun hn => (hc _ (List.getElem_mem hg)).2 _ (hh.member _ (h.index i hi) _ hg he)
      _ (hh.mem (h.index j hj)) hn (h.meet hi hj hm)

def costAt (Y : Instance ℕ) (u : ℚ) (ys : List ℕ) (t : ℚ) :=
  u * (units (active Y t) ys:ℚ)

theorem Place.finish (h : Place X Y xs (List.range n) u f a) (hu : 0 < u)
    (hc : Coloring Y n row) (hp : ∀ t, costAt Y u (List.range n) t ≤ v) :
    Inside X v xs (above u f row a) := by
  have hf (i) (hi : i ∈ xs) := List.mem_range.mp (h.index i hi)
  obtain ⟨t,ht⟩ := hc.peak
  refine ⟨fun i hi => add_nonneg (mul_nonneg (Nat.cast_nonneg _) hu.le) (h.bottom i hi),?_,?_⟩
  · intro i hi
    exact (h.high hu hi (ht _ (hf i hi))).trans ((mul_comm _ _).le.trans (hp t))
  · intro i hi j hj hn hm
    exact h.separate hu hi hj hn hm (fun hne =>
      hc.sep _ (hf _ hi) _ (hf _ hj) hne (h.meet hi hj hm))

theorem Hulls.count (h : Hulls W Y ys ps Z l r g row) (t : ℚ) :
    units (Box.active Z t) (List.range ps.length) = units (hull Y t) (Fast.groups ps) := by
  have he : ps = (List.range ps.length).map (fun i => ps[i]?.getD []) := by
    refine List.ext_getElem (by simp) ?_
    intro i hi hj
    simp [List.getElem_map,List.getElem_range,List.getElem?_eq_getElem hi]
  unfold Fast.groups
  conv_rhs => rw [he]
  rw [List.map_map,units,units,List.filter_map,List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro i hi
  have hl := List.mem_range.mp hi
  simp only [Function.comp_apply,List.getElem?_eq_getElem hl,Option.getD_some]
  exact Bool.eq_iff_iff.mpr (by simp [Box.active,h.active i hl])

theorem Hulls.charge (h : Hulls W Y ys ps Z l r g row)
    (hb : UnitBoxes Y b s ys (Fast.groups ps)) (hu : 0 < u) (hs : 0 < s) (t : ℚ) :
    costAt Z (b*u) (List.range ps.length) t ≤
      (1+2/(s:ℚ))*costAt Y u ys t + loss b s * u := by
  have hl := hb.load t
  rw [committed,← h.count t] at hl
  have hc : (s:ℚ) * (b * (units (Box.active Z t) (List.range ps.length) : ℚ)) ≤
      (s+2:ℚ) * units (Box.active Y t) ys + s * (loss b s:ℚ) := by exact_mod_cast hl
  have hpos : (0:ℚ) < s := by exact_mod_cast hs
  unfold costAt
  apply (mul_le_mul_iff_right₀ hpos).mp
  convert mul_le_mul_of_nonneg_right hc hu.le using 1 <;> field_simp

theorem groupCount (hb : UnitBoxes Y b s ys (Fast.groups ps)) : ps.length ≤ ys.length := by
  have h (xs : List (List ℕ)) (hn : ∀ x ∈ xs, x ≠ []) : xs.length ≤ xs.flatten.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have := List.length_pos_iff.mpr (hn x (by simp))
      have := ih (fun y hy => hn y (by simp [hy]))
      simp only [List.length_cons,List.flatten_cons,List.length_append]
      omega
  have hh := h _ (fun x hx => (hb.room x hx).1)
  rw [hb.perm.length_eq,Fast.groups,List.length_map] at hh
  exact hh

end DSA.RAM.UnitHeap.Multi
