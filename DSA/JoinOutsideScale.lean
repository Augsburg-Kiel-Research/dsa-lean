/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinOutside
public import DSA.JoinPivotTape
public import DSA.SmallMachine

@[expose] public section

/-!
# An order cap when the central heights are unbounded

The peak may be arbitrarily large compared to the outside maximum.
If stacking all the outside requests already costs less than the
target error, use a single stack. Otherwise the grouping order is
at most the number of input rows, so unary storage is polynomial.
-/

namespace DSA.Join.Pivot.Outside
open Machine Finset Box Box.Algorithm
open Machine.Boxing (Item item)
open Machine.Boxing.Layers (Cells encode label labels owner container)
open Box.Fine (pointwise height chooseOrder excess)
open Sparse
open scoped Classical

variable {n : ℕ} {X : Instance (Fin n)} {t h L : ℚ}

theorem order_cap (hh : 0 < h) (hl : h ≤ L) (he : excess L h < n*h) :
    chooseOrder (level L h) ≤ n := by
  let q := chooseOrder (level L h)
  have hq : (1:ℚ) ≤ q := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (Fine.order_ge_two _)
  have hL := hh.trans_le hl
  have hx : (q:ℚ)^11 * Fine.logs q ^ 4 * h ≤ 524288*L := (Fine.order_ratio hh hl).2
  have hu : (q:ℚ)^4 ≤ (q:ℚ)^11 * Fine.logs q ^ 4 :=
    (pow_le_pow_right₀ hq (by decide : 4 ≤ 11)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (Fine.logs_one _)))
  have hp : (0:ℚ) < q := by linarith
  have hz : (10:ℚ)^27*L < n*h*q^3 := (div_lt_iff₀ (by positivity : 0 < (q:ℚ)^3)).mp he
  suffices hh : (q:ℚ) ≤ n from Nat.cast_le.mp hh
  apply le_of_mul_le_mul_right _ (show 0 < h*(q:ℚ)^3 by positivity)
  linarith [mul_le_mul_of_nonneg_right hu hh.le]

def outside (t : ℚ) (xs : List Item) := xs.filter fun i => !(active t i)
def center (t : ℚ) (xs : List Item) := xs.filter (active t)

def high (xs : List Item) := (xs.map fun i => i.1.2.2).foldl max 0

def firstAddress (xs : List Item) (i : Item) :=
  ((xs.filter fun j => decide (j.2 < i.2)).map fun j => j.1.2.2).sum

def simple (xs : List Item) := xs.map (firstAddress xs)

def items (X : Instance (Fin n)) := (rows X).zipIdx

def omitted (X : Instance (Fin n)) (t : ℚ) :=
  (List.finRange n).filter fun i => !active t (item X Fin.valEmbedding i)

def direct (X : Instance (Fin n)) (t : ℚ) :=
  (List.finRange n).filter fun i => active t (item X Fin.valEmbedding i)

theorem items_eq (X : Instance (Fin n)) :
    items X = (List.finRange n).map (item X Fin.valEmbedding) :=
  input_items X

theorem outside_eq (X : Instance (Fin n)) (t : ℚ) :
    outside t (items X) = (omitted X t).map (item X Fin.valEmbedding) := by
  rw [outside,items_eq,List.filter_map]; rfl

theorem center_eq (X : Instance (Fin n)) (t : ℚ) :
    center t (items X) = (direct X t).map (item X Fin.valEmbedding) := by
  rw [center,items_eq,List.filter_map]; rfl

theorem active_iff (i : Fin n) : active t (item X Fin.valEmbedding i) ↔ X.Active i t := by
  rw [Sparse.active,Bool.and_eq_true]
  exact and_congr decide_eq_true_iff decide_eq_true_iff

theorem mem_omitted (i : Fin n) : i ∈ omitted X t ↔ ¬X.Active i t := by
  rw [omitted,List.mem_filter,← active_iff]
  simp

theorem mem_direct (i : Fin n) : i ∈ direct X t ↔ i ∈ X.live t := by
  simp [direct,active_iff]

theorem omitted_perm (X : Instance (Fin n)) (t : ℚ) :
    (omitted X t).Perm (rest X t).toList := by
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (nodup_toList _)).mpr
  intro i
  change i ∈ omitted X t ↔ _
  rw [mem_omitted]; simp [rest]

theorem high_le (X : Instance (Fin n)) (t : ℚ) (h : ℚ) :
    high (outside t (items X)) ≤ h ↔ 0 ≤ h ∧ ∀ i, ¬X.Active i t → X.height i ≤ h := by
  rw [outside_eq,high,fold_max_le,List.map_map]
  simp only [List.forall_mem_map,mem_omitted]
  rfl

theorem high_bounds (X : Instance (Fin n)) (t : ℚ) :
    let h := high (outside t (items X))
    (0 ≤ h ∧ ∀ i, ¬X.Active i t → X.height i ≤ h) ∧ h ≤ X.peak :=
  ⟨(high_le _ _ _).mp le_rfl,(high_le _ _ _).mpr ⟨X.peak_nonneg,fun i _ => X.height_le_peak i⟩⟩

theorem total_mass (hh : 0 ≤ h) (hs : ∀ i, ¬X.Active i t → X.height i ≤ h) :
    mass X univ ≤ X.peak+n*h := by
  have hl : mass X (rest X t) ≤ n*h := by
    refine (sum_le_card_nsmul _ _ h (fun i hi =>
      hs i (fun he => (mem_sdiff.mp hi).2 (X.mem_live.mpr he)))).trans ?_
    rw [nsmul_eq_mul]
    have he := (card_le_univ (rest X t)).trans_eq (Fintype.card_fin n)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) hh
  have hu : mass X (rest X t) + X.load t = mass X univ :=
    sum_sdiff (subset_univ (X.live t))
  linarith [X.load_le_peak t]

theorem simple_packed (hh : 0 ≤ h) (hs : ∀ i, ¬X.Active i t → X.height i ≤ h)
    (hu : X.peak+n*h ≤ L) : packed X L (simple (items X)) := by
  have ht := (total_mass hh hs).trans hu
  let key : Fin n → ℕ := Fin.val
  have hk : Function.Injective key := Fin.val_injective
  let z := addr X univ key
  refine ⟨z,?_,Rat.cast_nonneg.mpr ((mass_nonneg _ _).trans ht),
    fun i => Rat.cast_nonneg.mpr (mass_nonneg _ _),?_,?_⟩
  · rw [simple,items_eq,List.map_map]
    have he : List.ofFn z = (List.finRange n).map z := by rw [List.finRange,List.map_ofFn]; rfl
    rw [he]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply,firstAddress,List.filter_map,List.map_map]
    rw [← List.sum_toFinset _ ((List.nodup_finRange _).filter _),List.toFinset_filter]
    unfold z addr lower mass
    apply sum_congr _ (fun j _ => rfl)
    ext j
    simp [item,key]
  · intro i
    have hu : z i + X.height i ≤ L := by
      rw [show z = _ from rfl,top_eq hk (mem_univ i)]
      exact (mass_mono _ (filter_subset _ _)).trans ht
    exact_mod_cast hu
  · intro i j hn _
    exact_mod_cast (show z i + X.height i ≤ z j ∨ z j+X.height j ≤ z i from
      (lt_or_gt_of_ne (hk.ne hn)).imp (address_lt hk (mem_univ _)) (address_lt hk (mem_univ _)))

end DSA.Join.Pivot.Outside
