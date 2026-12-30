/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeFourGroups

@[expose] public section

/-!
# Intact pairs form a long alternating path after any low-peak deletion
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {X : Instance ι} {y : ι → ℝ} {S A : Finset ι}
    {w v : ι → ι → ℝ} {B H : ℝ} {i j : ι}


namespace Four
variable {n : ℕ} {p : Params} {s b : ℕ}
namespace Data
variable (d : Data p n) (D : Finset (Job n)) {δ : ℝ}

def gone (D : Finset (Job n)) (u : Bool) := univ.filter fun i => (i,u) ∈ D

theorem deletion (hl : ∀ t, total d.instanceOf (active d.instanceOf D t) ≤ δ) (u : Bool) :
    (gone D u).card * (if u then (d.h:ℝ)/2 else (d.h:ℝ)) ≤ δ := by
  let f := fun i : Fin n => (i,u)
  let t : ℚ := if u then 0 else 2*n
  have hh : (gone D u).image f ⊆ active d.instanceOf D t := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    apply mem_filter.mpr
    refine ⟨(mem_filter.mp hj).2,?_⟩
    have hle : (j.val:ℚ)+1 ≤ n := by exact_mod_cast j.isLt
    cases u <;> simp [Instance.Active,instanceOf,f,t] <;> linarith [Nat.cast_nonneg (α := ℚ) j.val]
  apply le_trans _ ((total_subset hh).trans (hl t))
  rw [total,sum_image (show Set.InjOn f _ from fun _ _ _ _ he => congrArg Prod.fst he)]
  cases u <;> simp [f,instanceOf]

def intact (D : Finset (Job n)) := univ \ (gone D true ∪ gone D false)

theorem kept {i : Fin n} (hi : i ∈ intact D) (u : Bool) : (i,u) ∈ univ \ D := by
  have hn := (mem_sdiff.mp hi).2
  exact mem_sdiff.mpr ⟨mem_univ _,fun h => hn (by cases u <;> simp [gone,h])⟩

theorem many_intact (hl : ∀ t, total d.instanceOf (active d.instanceOf D t) ≤ δ)
    (hd : 0 ≤ δ) : (n:ℝ)*(1-4*δ) ≤ (intact D).card := by
  have h₁ := d.deletion D hl true
  have h₂ := d.deletion D hl false
  simp only [Bool.false_eq_true,ite_true,ite_false] at h₁ h₂
  have hm : 3 ≤ (n:ℝ) := by exact_mod_cast d.many
  have hp : ((n:ℝ)+1/2)*d.h = 1 := by simpa using congrArg (fun x : ℚ => (x:ℝ)) d.peak
  have hu : ((gone D true ∪ gone D false).card:ℝ) ≤
      (gone D true).card + (gone D false).card := by exact_mod_cast card_union_le _ _
  have hb : ((gone D true ∪ gone D false).card:ℝ)*d.h ≤ 3*δ := by
    linarith [mul_le_mul_of_nonneg_right hu d.hp.le]
  have hc : ((gone D true ∪ gone D false).card:ℝ) ≤ 4*δ*n := by
    have h := mul_le_mul_of_nonneg_right hb (show 0 ≤ (n:ℝ)+1/2 by positivity)
    rw [mul_assoc, mul_comm (d.h:ℝ), hp,mul_one] at h
    nlinarith
  have he : (intact D).card + (gone D true ∪ gone D false).card = n := by
    unfold intact
    rw [card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fin]
  have he' : ((intact D).card:ℝ) + (gone D true ∪ gone D false).card = n := by exact_mod_cast he
  linarith

theorem path {V : Finset (Fin n)} (hs : V ⊆ intact D) (hn : V.Nonempty) :
    ∃ i ∈ V, Path d.instanceOf (d.addr false) (univ \ D) (change (small p d.instanceOf))
      (i,false) (2*V.card-1) := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    let j := V.max' hn
    have hj : j ∈ V := max'_mem _ _
    have hj' := hs hj
    have ha : Arc d.instanceOf (d.addr false) (j,true) (j,false) := by
      have hh := d.pos
      constructor
      · simp [Instance.Meet,instanceOf]; constructor <;> linarith [Nat.cast_nonneg (α := ℚ) n]
      · simp [addr,d.pos]
    have he : change (small p d.instanceOf) (j,true) (j,false) = 1 := by
      simp [change,d.class_eq]
    refine ⟨j,hj,?_⟩
    have hcard : ((V.erase j).card:ℝ) + 1 = V.card := by
      exact_mod_cast card_erase_add_one hj
    by_cases hne : (V.erase j).Nonempty
    · obtain ⟨i,hi,hp⟩ := ih _ (erase_ssubset hj) ((erase_subset _ _).trans hs) hne
      have hl : i < j := lt_of_le_of_ne (le_max' _ _ (mem_of_mem_erase hi)) (mem_erase.mp hi).1
      have hl' : (i.val:ℚ) < j.val := by exact_mod_cast hl
      have hm : Arc d.instanceOf (d.addr false) (i,false) (j,true) := by
        constructor
        · simp [Instance.Meet,instanceOf]
          constructor <;> linarith [Nat.cast_nonneg (α := ℚ) n]
        · exact (lt_add_of_pos_right _ (d.instanceOf.height_pos _)).trans_le
            (d.ordered false _ _ hl)
      have hd : change (small p d.instanceOf) (i,false) (j,true) = 1 := by
        simp [change,d.class_eq]
      have h := Path.step (Path.step hp (kept D hj' true) hm) (kept D hj' false) ha
      rw [hd,he,show (2:ℝ)*(V.erase j).card-1+1+1 = 2*V.card-1 by linarith] at h
      exact h
    · rw [not_nonempty_iff_eq_empty.mp hne,card_empty,Nat.cast_zero] at hcard
      have h := Path.step (w := change (small p d.instanceOf)) (Path.start (kept D hj' true))
        (kept D hj' false) ha
      rw [he,show (0:ℝ)+1 = 2*V.card-1 by linarith] at h
      exact h

theorem long_path (hl : ∀ t, total d.instanceOf (active d.instanceOf D t) ≤ δ)
    (hd : 0 ≤ δ) (hu : δ ≤ 1/8) :
    ∃ i c, Path d.instanceOf (d.addr false) (univ \ D) (change (small p d.instanceOf)) i c ∧
      2*n*(1-4*δ)-1 ≤ c := by
  have hh := d.many_intact D hl hd
  have hm : 3 ≤ (n:ℝ) := by exact_mod_cast d.many
  have hn : (intact D).Nonempty := card_pos.mp (by
    exact_mod_cast (show (0:ℝ) < (intact D).card by nlinarith))
  obtain ⟨i,_,hp⟩ := d.path D (Subset.rfl) hn
  exact ⟨_,_,hp,by linarith⟩

end Data

theorem four (q : Scale p s b) :
    ∃ d : Data p (number p), (d.h:ℝ) ≤ q.v ∧ Queue.Compatible d.instanceOf Prod.snd ∧
    d.instanceOf.peak = 1 ∧ d.top < 2 ∧ d.instanceOf.Fits (d.addr false) d.top ∧
    Single d.instanceOf (d.addr false) univ (small p d.instanceOf) 3 ∧
    d.instanceOf.Fits (d.addr true) d.top ∧
    Single d.instanceOf (d.addr true) univ (small p d.instanceOf) 1 ∧
    ∀ D δ, 0 ≤ δ → δ ≤ 1/8 → (∀ t, total d.instanceOf (active d.instanceOf D t) ≤ δ) →
    ∃ i c, Path d.instanceOf (d.addr false) (univ \ D) (change (small p d.instanceOf)) i c ∧
      2*number p*(1-4*δ)-1 ≤ c := by
  obtain ⟨d,h⟩ := data q
  exact ⟨d,h,d.queues,d.normalized,d.lt_two,d.fits false,d.bad,d.fits true,d.good,
    fun D _ hd hu hl => d.long_path D hl hd hu⟩

end Four
end
end DSA.Batch.Change
