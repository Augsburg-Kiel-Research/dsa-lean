/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchPlacement

@[expose] public section

/-!
# Peak of the object instance

Only three live batches per queue need a surcharge, independent of
the number of comparison rectangles.
-/
namespace DSA.Batch.Family
open Finset
open scoped Classical

variable {ι κ : Type} [Fintype κ] {X : Instance ι} {S : Finset ι} {a V : ℝ}

theorem load_total {α : Type} [Fintype α] (Y : Instance α) (t : ℚ) :
    (Y.load t:ℝ) = total Y (Y.live t) := by
  unfold Instance.load total
  exact map_sum (Rat.castHom ℝ) _ _

theorem parts [Fintype ι] [DecidableEq ι] (t : ℚ) :
    ((individuals X S).load t:ℝ) + total X (active X S t) = (X.load t:ℝ) := by
  rw [load_total,load_total,total,Instance.live,sum_filter]
  let g (i : ι) := if X.Active i t then (X.height i:ℝ) else 0
  have he : ∑ i : {i // i ∉ S}, g i = ∑ i ∈ univ \ S, g i :=
    (sum_subtype (univ \ S) (p := fun i => i ∉ S) (fun i => by simp) g).symm
  change (∑ i : {i // i ∉ S}, g i) + _ = _
  rw [he,total,active,sum_filter,total,Instance.live,sum_filter]
  exact sum_sdiff (subset_univ S) (f := g)

variable (F : Family X S a V κ)

theorem box_load (ha : 0 ≤ a) (t : ℚ) :
    (F.boxes.load t:ℝ) ≤ (1+a)*(total X (active X S t)+3*Fintype.card κ*V) := by
  have hc : (F.boxes.live t).card = ∑ q, ((F.hull q).live t).card := by
    simpa [assigned] using F.assigned_card (ρ := Fin 0) (fun _ => none) none t
  have hp : Portions X S (Fin.elim0 : Fin 0 → Window)
      (fun i _ => (X.height i:ℝ)) :=
    ⟨fun i _ _ => (X.height_pos i).le,fun i _ => by simp,
      fun _ _ r => Fin.elim0 r⟩
  have hsub : ∑ q, total X (active X (F.sub q) t) ≤ total X (active X S t) :=
    F.sub_load hp none t
  have hb (q : κ) : (((F.hull q).live t).card:ℝ)*V ≤
      (1+a)*(total X (active X (F.sub q) t)+3*V) := by
    apply (mul_le_mul_of_nonneg_left (F.lower q) (Nat.cast_nonneg _)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (((F.lines q).count t).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (F.upper q) (by norm_num)) _))
      (by positivity)
  rw [load_total,total]
  simp_rw [F.uniform]
  rw [sum_const,nsmul_eq_mul,hc,Nat.cast_sum,sum_mul]
  apply (sum_le_sum (s := univ) (fun q _ => hb q)).trans
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,
    mul_left_comm (Fintype.card κ:ℝ),← mul_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add_left hsub _) (by positivity)

theorem peak [Fintype ι] [DecidableEq ι] (ha : 0 ≤ a) (ha' : a ≤ 1/100)
    (hV : Fintype.card κ * V ≤ a/32) (hx : X.peak ≤ 1) : F.objects.peak ≤ 2 := by
  apply Instance.peak_le
  intro t
  have ht : (X.load t:ℝ) ≤ 1 := by exact_mod_cast (X.load_le_peak t).trans hx
  have hi : 0 ≤ ((individuals X S).load t:ℝ) := by
    rw [load_total]
    exact sum_nonneg fun i _ => ((individuals X S).height_pos i).le
  have hs : total X (active X S t)+3*Fintype.card κ*V ≤
      1-((individuals X S).load t:ℝ)+3/3200 := by
    linarith [parts (X := X) (S := S) t]
  have hb := (F.box_load ha t).trans (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [objects,Box.combine_total]
  have hu : ((individuals X S).load t:ℝ) + (F.boxes.load t:ℝ) ≤ 2 := by
    nlinarith [mul_nonneg ha hi]
  exact_mod_cast hu

end DSA.Batch.Family
