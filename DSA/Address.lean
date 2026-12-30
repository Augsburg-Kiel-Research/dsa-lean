/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Root
public import DSA.SweepMenuIndices
public import DSA.LocalPacking

@[expose] public section

/-!
# The finite address choices

A destination is overflow or a cell on one of the nested grids. Explicit
reservations are pairs of cuts on the finest grid. Empty and reversed
intervals fail the eligibility test for every positive request.
-/
namespace DSA.Address
open Parameters Reserve.Scales Sweep

abbrev Cell (D : ℕ) := Σ j : Fin (D+2), Fin (count (base D) j.val)
abbrev Shared (D : ℕ) := Option (Cell D)
abbrev Cut (D : ℕ) := Fin (count (base D) (D+1) + 1)
abbrev Fixed (D : ℕ) := Cut D × Cut D
abbrev Choice (D : ℕ) := Shared D ⊕ Fixed D

def turns (D : ℕ) := count (base D) (D+1)
def overflow (D : ℕ) : ℚ := 128 / D
def main (D : ℕ) : ℚ := (1+error D)*(1+error D)
def height (D : ℕ) : ℚ := (1+error D)*(1+error D+overflow D)

variable {D : ℕ}

theorem shared_count (D : ℕ) : Fintype.card (Shared D) = destinations D (base D) := by
  simp only [Shared,Cell,Fintype.card_option,Fintype.card_sigma,Fintype.card_fin,destinations]
  rw [Fin.sum_univ_eq_sum_range,add_comm]

theorem choice_count (D : ℕ) :
    Fintype.card (Choice D) = destinations D (base D) + (turns D + 1)^2 := by
  rw [Fintype.card_sum,shared_count,Fintype.card_prod,Fintype.card_fin,pow_two]
  rfl

noncomputable def number (D : ℕ) := DSA.Menu.number D
noncomputable def option (D : ℕ) := DSA.Menu.option D
noncomputable def shared (D : ℕ) : Fin (Fintype.card (Shared D)) ↪ Choice D :=
  ⟨fun i => Sum.inl ((number D).symm i),fun _ _ h => (number D).symm.injective (Sum.inl.inj h)⟩
noncomputable def out (D : ℕ) := number D none

def cellWidth (c : Cell D) := w (base D) c.1.val
def bottom (c : Cell D) : ℚ := c.2.val * cellWidth c
def cut (u : Cut D) : ℚ := u.val * w (base D) (D+1)

def budget : Shared D → ℚ
  | none => overflow D
  | some c => (1+error D)*cellWidth c

def interval : Shared D → Segment
  | none => ⟨main D,height D⟩
  | some c => ⟨main D*bottom c,main D*(bottom c+cellWidth c)⟩

def span : Choice D → Segment
  | .inl d => interval d
  | .inr u => ⟨main D*cut u.1,main D*cut u.2⟩

def ok (x y : Choice D) : Prop :=
  (span x).hi ≤ (span y).lo ∨ (span y).hi ≤ (span x).lo ∨
    ∃ d : Shared D, x = .inl d ∧ y = .inl d

def legal (h : ℚ) : Choice D → Prop
  | .inl none => h < band (base D) 0
  | .inl (some c) => h ≤ β (base D) * cellWidth c
  | .inr u => band (base D) (D+1) ≤ h ∧ cut u.1 + h ≤ cut u.2

instance (h : ℚ) (x : Choice D) : Decidable (legal h x) := by
  rcases x with (_|c)|u <;> unfold legal <;> infer_instance

theorem base_pos (hd : 1024 ≤ D) : 0 < base D :=
  lt_of_lt_of_le (by omega) (base_large hd)

theorem main_ge (D : ℕ) : 1 ≤ main D :=
  have h : 1 ≤ 1+error D := le_add_of_nonneg_right (by unfold error; positivity)
  one_le_mul_of_one_le_of_one_le h h

theorem main_pos (D : ℕ) : 0 < main D := zero_lt_one.trans_le (main_ge D)

theorem height_ge (D : ℕ) : main D ≤ height D := by
  apply mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by unfold overflow; positivity))
  unfold error
  positivity

theorem cell_pos (hd : 1024 ≤ D) (c : Cell D) : 0 < cellWidth c := w_pos (base_pos hd) _

theorem cell_le (hd : 1024 ≤ D) (c : Cell D) : bottom c + cellWidth c ≤ 1 := by
  have hp := count_pos (base_pos hd) c.1.val
  rw [bottom,← add_one_mul,cellWidth,w,← mul_div_assoc,mul_one,div_le_one (by positivity)]
  exact_mod_cast c.2.isLt

theorem cut_bounds (hd : 1024 ≤ D) (u : Cut D) : 0 ≤ cut u ∧ cut u ≤ 1 := by
  have hp := count_pos (base_pos hd) (D+1)
  unfold cut w
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc,mul_one,div_le_one (by positivity)]
  exact_mod_cast (Nat.le_of_lt_succ u.isLt)

theorem budget_nonneg (hd : 1024 ≤ D) (c : Shared D) : 0 ≤ budget c := by
  cases c with
  | none => unfold budget overflow; positivity
  | some c =>
    have := cell_pos hd c
    have := error_pos hd
    unfold budget
    positivity

theorem space (c : Shared D) :
    (1+error D)*budget c = (interval c).hi - (interval c).lo := by
  cases c <;> simp only [interval,budget,main,height] <;> ring

theorem bounds (hd : 1024 ≤ D) (x : Choice D) :
    0 ≤ (span x).lo ∧ (span x).hi ≤ height D := by
  have hm := main_pos D
  rcases x with (_|c)|u
  · exact ⟨hm.le, le_rfl⟩
  · have := cell_pos hd c
    exact ⟨mul_nonneg hm.le (mul_nonneg (by positivity) this.le),
      (mul_le_of_le_one_right hm.le (cell_le hd c)).trans (height_ge D)⟩
  · exact ⟨mul_nonneg hm.le (cut_bounds hd u.1).1,
      (mul_le_of_le_one_right hm.le (cut_bounds hd u.2).2).trans (height_ge D)⟩

theorem ok_symm {x y : Choice D} (h : ok x y) : ok y x := by
  rcases h with h | h | ⟨d,rfl,rfl⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨d,rfl,rfl⟩)

theorem ok_out (hd : 1024 ≤ D) (x : Choice D) : ok (.inl none) x := by
  rcases x with (_|c)|u
  · exact Or.inr (Or.inr ⟨none,rfl,rfl⟩)
  · exact Or.inr (Or.inl (mul_le_of_le_one_right (main_pos D).le (cell_le hd c)))
  · exact Or.inr (Or.inl (mul_le_of_le_one_right (main_pos D).le (cut_bounds hd u.2).2))

theorem β_small (hd : 1024 ≤ D) : β (base D) ≤ Box.rho (error D) / 4 := by
  have hp := base_pos hd
  have hS : 10^6 ≤ base D := Nat.le_mul_of_pos_right _ (Nat.pow_pos (Trial.stages_pos hd))
  have hs : (10 : ℚ)^6 ≤ base D := by exact_mod_cast hS
  have he : Box.order (error D) = 32 * base D := by
    have hh : 32 / error D = ((32 * base D : ℕ) : ℚ) := by simp [error]
    rw [Box.order,hh,Nat.ceil_natCast]
  have hb : (8 : ℚ)*10^13*32^7 ≤ (base D : ℚ)^7 :=
    le_trans (by norm_num : (8 : ℚ)*10^13*32^7 ≤ (10^6:ℚ)^7)
      (pow_le_pow_left₀ (by norm_num) hs _)
  rw [β,Box.rho,he,error]
  push_cast
  field_simp
  linarith

theorem β_le (hd : 1024 ≤ D) : β (base D) ≤ 1 := by
  have hh : (1 : ℚ) ≤ base D := by exact_mod_cast base_pos hd
  exact one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (n := 15) hh) |>.trans
    (by norm_num)

theorem coarse_eq {S : ℕ} (hs : 0 < S) : band S 0 = 1 / (S : ℚ)^405 := by
  simp only [band,w,count,rows,pow_zero,mul_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem coarse_small (hd : 1024 ≤ D) : band (base D) 0 ≤ β (base D) * overflow D := by
  have h := base_large hd
  have hs : (D : ℚ) ≤ base D := by exact_mod_cast (show D ≤ base D by omega)
  have hp : (0 : ℚ) < D := by exact_mod_cast (show 0 < D by omega)
  have h1 : (1 : ℚ) ≤ base D := by exact_mod_cast base_pos hd
  have hb : 1 / (base D : ℚ) ≤ overflow D :=
    (one_div_le_one_div_of_le hp hs).trans (div_le_div_of_nonneg_right (by norm_num) hp.le)
  rw [coarse_eq (base_pos hd),β]
  calc
    _ ≤ 1 / (base D : ℚ)^16 := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ h1 (by decide))
    _ = 1 / (base D : ℚ)^15 * (1 / (base D : ℚ)) := by rw [pow_succ, one_div_mul_one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

theorem shared_bound (hd : 1024 ≤ D) {h : ℚ} {c : Shared D} (he : legal h (.inl c)) :
    h ≤ β (base D) * budget c := by
  cases c with
  | none => exact (le_of_lt he).trans (coarse_small hd)
  | some c =>
    have ha := error_pos hd
    exact le_trans he (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (cell_pos hd c).le (le_add_of_nonneg_right ha.le))
      (by unfold β; positivity))

theorem shared_small (hd : 1024 ≤ D) {h : ℚ} {c : Shared D} (he : legal h (.inl c)) :
    h ≤ Box.rho (error D) * budget c :=
  (shared_bound hd he).trans (mul_le_mul_of_nonneg_right
    ((β_small hd).trans (div_le_self (Box.rho_pos (error_pos hd)).le (by norm_num)))
      (budget_nonneg hd c))

theorem enough (hd : 1024 ≤ D) {h : ℚ} (hh : 0 < h) {x : Choice D} (he : legal h x) :
    (span x).lo + h ≤ (span x).hi := by
  cases x with
  | inl c =>
    have ha := error_pos hd
    have hu := (shared_bound hd he).trans
      (mul_le_of_le_one_left (budget_nonneg hd c) (β_le hd))
    have hb := hu.trans (le_mul_of_one_le_left (budget_nonneg hd c)
      (le_add_of_nonneg_right ha.le))
    rw [space] at hb
    exact (le_sub_iff_add_le'.mp hb)
  | inr u =>
    obtain ⟨_,hs⟩ := he
    have hb := mul_le_mul_of_nonneg_left hs (main_pos D).le
    rw [mul_add] at hb
    exact (add_le_add_right (le_mul_of_one_le_left hh.le (main_ge D)) _).trans hb

theorem shared_out (D : ℕ) : shared D (out D) = .inl none := by
  change Sum.inl ((number D).symm (number D none)) = _
  rw [Equiv.symm_apply_apply]

end DSA.Address
