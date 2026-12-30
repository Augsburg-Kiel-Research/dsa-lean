/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectPack
public import DSA.BoxFamilies

@[expose] public section

namespace DSA.Project
open Finset
open scoped Classical
noncomputable section

/-! A comparison higher than the grid threshold requires no depth
argument. Color the large lifetimes using unit rows and put all other
nominal records below them. The program itself need not test this case. -/

open Box.Availability
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι} {p : Params}
  {y : ι → ℝ} {H : ℝ} {P : Partition X p y} {Q : Frame X p y H}
  {k : ℕ} {e : Entry ι} {i : ι} {t : ℚ}
variable {γ : Type} [Fintype γ] {Y : Instance γ} {M : Menu P Q}

variable (hc : Box.Compressed X p.τ (tiny X p) Y)

omit [DecidableEq ι] in
include hc in
theorem minimum (j : Objects X p γ) : p.h ≤ (objects X p Y).height j := by
  rcases j with i|b
  · exact (mem_rest.mp i.property).le
  exact p.hB.trans_eq (hc.height b).symm

omit [DecidableEq ι] in
include hc in
theorem peak (hp : X.peak ≤ 1) : (objects X p Y).peak ≤ 1 + 6*p.τ := by
  apply Instance.peak_le
  intro t
  rw [objects,Box.combine_total]
  refine (add_le_add le_rfl (hc.total t)).trans ?_
  rw [← add_assoc,Box.load_eq (Box.Ordinary.restrictTo _ _)]
  have he := Box.Ordinary.restrict_load X (rest X p) X.height t
  refine add_le_add_left ?_ _
  exact ((congrArg (· + (∑ i ∈ Box.here X (tiny X p) t, X.height i)) he).trans
    (split_mass p X X.height t)).trans_le ((X.load_le_peak t).trans hp)

omit [DecidableEq ι] in
include hc in
theorem peak_two (hp : X.peak ≤ 1) : (objects X p Y).peak ≤ 2 :=
  (peak hc hp).trans (by linarith [p.τsmall])

omit [DecidableEq ι] in
include hc in
theorem max_height (hp : X.peak ≤ 1) (j : Objects X p γ) : (objects X p Y).height j ≤ 1 := by
  rcases j with i|b
  · exact (X.height_le_peak _).trans hp
  exact (hc.height b).trans_le (p.Bτ.trans p.τ1)

omit [DecidableEq ι] in
include hc in
theorem large_load (hp : X.peak ≤ 1) (t : ℚ) :
    ∑ j ∈ Box.here (objects X p Y) (large (objects X p Y) p) t,
      (objects X p Y).height j ≤ 1 := by
  let Z := objects X p Y
  let w (j) := if p.η < Z.height j then Z.height j else 0
  have he : (∑ j ∈ Box.here Z (large Z p) t, Z.height j) = load Z w t := by
    rw [Box.here,sum_filter,large,sum_filter,load]
    refine sum_congr rfl fun j _ => ?_
    unfold w
    split_ifs <;> rfl
  rw [he]
  unfold Z
  rw [objects,Box.combine_load]
  have hz : load Y (fun b => w (.inr b)) t = 0 := by
    refine sum_eq_zero fun b _ => ?_
    have hs : Z.height (.inr b) ≤ p.η := (hc.height b).trans_le (p.Bτ.trans p.τη)
    simp [w,hs.not_gt]
  rw [hz,add_zero]
  let W := Box.Ordinary.restrictTo X (rest X p)
  apply le_trans _ (show W.load t ≤ 1 from
    (Box.load_eq W t).trans_le ((Box.Ordinary.restrict_load X (rest X p) X.height t).trans_le
      ((Box.Ordinary.here_le X _ _).trans hp)))
  rw [Box.load_eq]
  refine sum_le_sum fun i _ => ?_
  change (if W.Active i t then w (.inl i) else 0) ≤ if W.Active i t then W.height i else 0
  unfold w
  split_ifs <;> first | exact le_rfl | exact (W.pos i).le

omit [DecidableEq ι] in
include hc in
theorem high [DecidableEq γ] (hp : X.peak ≤ 1) :
    (objects X p Y).Feasible (p.U:ℝ) := by
  let Z := objects X p Y
  let S := large Z p
  let m := ⌈1/p.η⌉₊
  have hcard (t : ℚ) : (S.filter fun i => Z.Active i t).card ≤ m := by
    have hh : ∑ _j ∈ Box.here Z S t, p.η ≤ 1 :=
      (sum_le_sum fun _ hj => (mem_large.mp (mem_filter.mp hj).1).le).trans (large_load hc hp t)
    rw [sum_const,nsmul_eq_mul] at hh
    exact Nat.cast_le (α := ℚ) |>.mp (((le_div_iff₀ p.ηp).mpr hh).trans (Nat.le_ceil _))
  obtain ⟨c,hc',hs⟩ := Z.coloring S m hcard
  let f (i) := decide (i ∈ S)
  have hl (t) : load Z (fun i => if f i = false then Z.height i else 0) t ≤ 1+6*p.τ := by
    apply le_trans _ ((Z.load_le_peak t).trans (peak hc hp))
    rw [Box.load_eq]
    refine sum_le_sum fun i _ => ?_
    dsimp only
    split_ifs <;> first | exact le_rfl | exact (Z.pos i).le
  have hh (i : Objects X p γ) (hi : f i = false) : Z.height i ≤ Box.rho p.b*(1+6*p.τ) := by
    have h : i ∉ S := of_decide_eq_false hi
    have hm : Z.height i ≤ p.η := le_of_not_gt (fun hl => h (mem_large.mpr hl))
    exact hm.trans (p.ηρ.trans (le_mul_of_one_le_right (Box.rho_pos p.bp).le
      (by linarith [p.τp])))
  have hu : (1+p.b)*(1+6*p.τ) ≤ width (0,2) := by
    change (1+p.b)*(1+6*p.τ) ≤ (2:ℚ)-0
    nlinarith [p.bl,p.τsmall,p.bp,p.τp]
  obtain ⟨v,hv⟩ := pack_small f p.bp p.b1 hu hl hh
  let u (i) := if i ∈ S then 2+(c i:ℚ) else v i
  have small (i) (hi : i ∉ S) : f i = false := decide_eq_false hi
  have h1 (i) (hi : i ∉ S) : v i + Z.height i ≤ 2 := (hv.1 i (small _ hi)).2
  have h2 (i) (hi : i ∈ S) : (c i:ℚ)+1 ≤ m := by exact_mod_cast hc' i hi
  have top (i) : u i + Z.height i ≤ p.U := by
    have he : (p.U:ℚ) = 2+m := by simp [Params.U,m]
    rw [he]
    unfold u
    split
    next hi => linarith [h2 _ hi,show Z.height i ≤ 1 from max_height hc hp i]
    next hi => linarith [h1 _ hi,Nat.cast_nonneg (α := ℚ) m]
  have bot (i) : 0 ≤ u i := by
    unfold u
    split
    · positivity
    next hi => exact (hv.1 i (small _ hi)).1
  have sep (i j) (hn : i ≠ j) (hm : Z.Meet i j) :
      u i + Z.height i ≤ u j ∨ u j + Z.height j ≤ u i := by
    unfold u
    split_ifs with hi hj hj
    · rcases lt_or_gt_of_ne (hs _ hi _ hj hn hm) with h|h
      · left
        linarith [show (c i:ℚ)+1 ≤ c j by exact_mod_cast h,show Z.height i ≤ 1 from max_height hc hp i]
      right
      linarith [show (c j:ℚ)+1 ≤ c i by exact_mod_cast h,show Z.height j ≤ 1 from max_height hc hp j]
    · right; linarith [h1 _ hj,Nat.cast_nonneg (α := ℚ) (c i)]
    · left; linarith [h1 _ hi,Nat.cast_nonneg (α := ℚ) (c j)]
    exact hv.2 i j (small _ hi) (small _ hj) hn hm
  exact ⟨fun i => u i,Nat.cast_nonneg _,fun i => by exact_mod_cast bot i,
    fun i => by exact_mod_cast top i,fun i j hn hm => by exact_mod_cast sep i j hn hm⟩

include hc in
theorem comparison [DecidableEq γ] (hp : X.peak = 1) (hy : X.Fits y H) (P : Partition X p y) :
    (objects X p Y).Feasible (((p.nominal*(1+p.b):ℚ):ℝ)*H) := by
  rcases le_total H (p.U:ℝ) with h|h
  · obtain ⟨Q⟩ := Frame.exists p hy hp h
    obtain ⟨M⟩ := Menu.construct P Q
    obtain ⟨r⟩ := Route.construct M hc
    obtain ⟨v,hv⟩ := r.nominal
    refine ⟨v,hv.mono ?_⟩
    rw [Rat.cast_mul,Rat.cast_mul,mul_assoc,Rat.cast_add,Rat.cast_one]
    exact mul_le_mul_of_nonneg_left Q.cap
      (by exact_mod_cast zero_le_one.trans p.nominal_ge)
  obtain ⟨v,hv⟩ := high hc hp.le
  refine ⟨v,hv.mono (h.trans (le_mul_of_one_le_left hy.nonneg ?_))⟩
  exact_mod_cast one_le_mul_of_one_le_of_one_le p.nominal_ge
    (le_add_of_nonneg_right p.bp.le)

end
end DSA.Project
