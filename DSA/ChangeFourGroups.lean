/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeFour

@[expose] public section

/-!
# Group counts and peak of the two queues
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {X : Instance ι} {y : ι → ℝ} {S A : Finset ι}
    {w v : ι → ι → ℝ} {B H : ℝ} {i j : ι}


namespace Four.Data
variable {n : ℕ} {p : Params} (d : Data p n)

def group (t : ℚ) (i : Job n) : ℝ :=
  if i.2 then (if t < 2*i.1.val+2 then 3 else 1)
  else if t < 2*i.1.val+3 then 2 else 0

theorem bad : Single d.instanceOf (d.addr false) univ (small p d.instanceOf) 3 := by
  intro t
  refine Potential.budget ⟨group t,?_,?_⟩
  · intro i _
    unfold group
    split <;> split <;> norm_num
  rintro ⟨i,u⟩ hi ⟨j,v⟩ hj ha
  have hh := d.mono _ _ _ ha.2
  have hv : (i.val:ℚ) ≤ j.val := by exact_mod_cast (show i ≤ j from hh)
  have ht := (mem_filter.mp hi).2
  have hu := (mem_filter.mp hj).2
  rw [change,d.class_eq,d.class_eq]
  cases u <;> cases v
  · simp [group]
    split <;> split <;> norm_num; linarith
  · have hl : (i.val:ℚ)+1 ≤ j.val := by
      have hn : i ≠ j := by
        rintro rfl
        have h := ha.2
        simp [addr] at h
        linarith [d.hp,d.pos]
      exact_mod_cast (show i.val+1 ≤ j.val from (lt_of_le_of_ne (show i ≤ j from hh) hn))
    simp [group]
    split <;> split <;> norm_num; linarith
  · simp [Instance.Active,instanceOf] at ht hu
    simp [group]
    split <;> split <;> norm_num <;> linarith
  · simp [group]
    split <;> split <;> norm_num; linarith

theorem good : Single d.instanceOf (d.addr true) univ (small p d.instanceOf) 1 := by
  intro t
  refine Potential.budget ⟨fun i => if i.2 then 1 else 0,?_,?_⟩
  · intro i _
    split <;> norm_num
  rintro ⟨i,u⟩ hi ⟨j,v⟩ hj ha
  rw [change,d.class_eq,d.class_eq]
  cases u <;> cases v <;> norm_num
  have hh := d.mono _ _ _ ha.2
  have hn : i ≠ j := by
    rintro rfl
    have h := ha.2
    simp [addr] at h
    linarith [d.hp,d.pos]
  have hl : (i.val:ℚ)+1 ≤ j.val := by
    exact_mod_cast (show i.val+1 ≤ j.val from (lt_of_le_of_ne (show i ≤ j from hh) hn))
  have ht := (mem_filter.mp hi).2
  have hu := (mem_filter.mp hj).2
  simp [Instance.Active,instanceOf] at ht hu
  linarith

def pair (t : ℚ) (i : Fin n) :=
  (if d.instanceOf.Active (i,true) t then d.h/2 else 0) +
  (if d.instanceOf.Active (i,false) t then d.h else 0)

def both (t : ℚ) (i : Fin n) := 2*i.val+2 ≤ t ∧ t < 2*i.val+3

theorem only {t : ℚ} {i j : Fin n} (hi : both t i) (hj : both t j) : i = j := by
  have aux (a b : Fin n) (ha : both t a) (hb : both t b) : b ≤ a := by
    by_contra! h
    have hl : (a.val:ℚ)+1 ≤ b.val := by exact_mod_cast (show a.val+1 ≤ b.val from h)
    linarith [ha.2,hb.1]
  exact le_antisymm (aux _ _ hj hi) (aux _ _ hi hj)

theorem load (t : ℚ) : d.instanceOf.load t = ∑ i, d.pair t i := by
  rw [Instance.load,Instance.live,sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  rfl

theorem peak_le (t : ℚ) : d.instanceOf.load t ≤ 1 := by
  let V := univ.filter (both (n := n) t)
  have hc : V.card ≤ 1 := card_le_one.mpr
    (fun _ hi _ hj => only (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  rw [d.load]
  calc
    _ ≤ ∑ i : Fin n, (d.h + if both t i then d.h/2 else 0) := by
      apply sum_le_sum
      intro i _
      unfold pair
      split <;> split <;> split <;> try linarith [d.pos]
      rename_i ha hb hn
      exact False.elim (hn ⟨hb.1,ha.2⟩)
    _ = n*d.h + V.card*(d.h/2) := by
      rw [sum_add_distrib,← sum_filter]
      simp [V]
    _ ≤ 1 := by
      have h : (V.card:ℚ) ≤ 1 := by exact_mod_cast hc
      nlinarith [d.pos,d.peak]

theorem normalized : d.instanceOf.peak = 1 := by
  apply le_antisymm (d.instanceOf.peak_le d.peak_le)
  apply le_trans _ (d.instanceOf.load_le_peak (2*n))
  rw [d.load]
  have hn := d.many
  let last : Fin n := ⟨n-1,by omega⟩
  have he : (last.val:ℚ)+1 = n := by exact_mod_cast (show last.val+1 = n by unfold last; simp; omega)
  calc
    1 = ∑ i : Fin n, (d.h + if i = last then d.h/2 else 0) := by
      rw [sum_add_distrib]
      simp
      linarith [d.peak]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      have hle : (i.val:ℚ)+1 ≤ n := by exact_mod_cast i.isLt
      have h₁ : d.instanceOf.Active (i,false) (2*n) := by
        simp [Instance.Active,instanceOf]
        linarith
      rw [pair,ite_eq_left h₁]
      by_cases hl : i = last
      · subst i
        have h₂ : d.instanceOf.Active (last,true) (2*n) := by
          simp [Instance.Active,instanceOf]
          linarith
        rw [ite_eq_left h₂,ite_eq_left rfl]
        linarith
      · rw [ite_eq_right hl]
        split <;> linarith [d.pos]

end Four.Data
end
end DSA.Batch.Change
