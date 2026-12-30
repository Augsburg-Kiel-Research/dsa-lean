/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.GridMiddle

@[expose] public section

/-!
# Size and load of the middle of the grid

In one round, each red terminal contributes two red children, and each
blue terminal contributes one. Thus the number of red terminals increases
by exactly the old number of terminals.
-/

namespace DSA.Hardness.Grid
open Finset

variable {J I : Type} (R : Type) [Fintype R] {b : ℕ}

def rooms (d : ℕ) := Fintype.card R * ((3^d + 1)/2)

theorem twice_rooms (d : ℕ) :
    2 * rooms R d = Fintype.card R * 3^d + Fintype.card R := by
  have h : 3^d % 2 = 1 := by
    induction d with
    | zero => rfl
    | succ d ih => rw [pow_succ]; omega
  unfold rooms
  rw [Nat.mul_left_comm, show 2*((3^d+1)/2) = 3^d+1 by omega, Nat.mul_add, Nat.mul_one]

def reds [Fintype J] (P : Prefix J) := univ.filter (fun j : P.Last => P.red j.val = true)

theorem reds_next [Fintype J] (P : Prefix J) (hb : 0 < b) :
    (reds (P.extend hb)).card = (reds P).card + Fintype.card P.Last := by
  unfold reds
  rw [card_eq_sum_ones, card_eq_sum_ones, sum_filter, sum_filter,
    ← (P.lastEquiv hb).symm.sum_comp, Fintype.sum_prod_type]
  conv_rhs => rhs; rw [← card_univ, card_eq_sum_ones]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  change (∑ i : Fin 3, if (P.extend hb).red (P.child hb j i).val = true then 1 else 0) = _
  rw [Fin.sum_univ_three]
  cases h : P.red j.val <;> simp [P.child_red, h]

theorem color_total [Fintype J] (P : Prefix J) :
    (reds P).card + P.blues.card = Fintype.card P.Last := by
  classical
  have e : P.blues =
      (univ.filter (fun j : P.Last => ¬ P.red j.val = true)).image Subtype.val := by
    ext j
    rw [P.mem_blues, mem_image]
    constructor
    · rintro ⟨hj,hr⟩
      exact ⟨⟨j,hj⟩, mem_filter.mpr ⟨mem_univ _, by simp [hr]⟩,rfl⟩
    · rintro ⟨k,hk,rfl⟩
      exact ⟨k.property, by simpa using (mem_filter.mp hk).2⟩
  rw [e, card_image_of_injective _ Subtype.val_injective, reds, card_filter_add_card_filter_not,
    card_univ]

structure Spec (d b : ℕ) (u : Prefix.Built) : Prop where
  time : u.P.T = 8*d
  jobs : 2*Fintype.card u.J + 5*Fintype.card R = 7*(Fintype.card R*3^d)
  terminals : Fintype.card u.P.Last = Fintype.card R * 3^d
  uniform : u.P.Uniform (7*b)
  max : u.P.heightBound (7*b*3^d)
  red : (reds u.P).card = rooms R d
  full : ∀ t : ℕ, t ≤ u.P.T → u.P.input.load t = ((Fintype.card R*(7*b*3^d) : ℕ) : ℚ)

theorem init_spec (hb : 0 < b) : Spec R 0 b (init R hb) := by
  have n : Fintype.card (init R hb).P.Last = Fintype.card R :=
    Fintype.card_congr ⟨Subtype.val, fun i => ⟨i,rfl⟩, fun _ => rfl, fun _ => rfl⟩
  constructor
  · rfl
  · change 2*Fintype.card R + _ = _
    ring
  · simpa using n
  · exact fun _ => rfl
  · intro j
    change 7*b ≤ _
    simp
  · have h : reds (init R hb).P = univ := by
      exact filter_true_of_mem fun _ _ => rfl
    rw [h, card_univ, n]
    simp [rooms]
  · intro t ht
    change t ≤ 0 at ht
    obtain rfl : t = 0 := by omega
    have h : (init R hb).P.input.live 0 = univ := by
      ext j
      simp [Instance.live, Prefix.input, Instance.Active, init]
    rw [Nat.cast_zero, Instance.load, h]
    change (∑ _ : R, ((7*b : ℕ) : ℚ)) = _
    simp

theorem grow_spec {d : ℕ} (u : Prefix.Built) (hb : 0 < b) (s : Spec R d (3*b) u) :
    Spec R (d+1) b (Prefix.grow u hb) := by
  have hn : Fintype.card R * 3^(d+1) = 3*(Fintype.card R * 3^d) := by rw [pow_succ]; ring
  have hw : 7*b*3^(d+1) = 7*(3*b)*3^d := by rw [pow_succ]; ring
  have hu : u.P.Uniform (21*b) := by rw [show 21*b = 7*(3*b) by omega]; exact s.uniform
  constructor
  · change u.P.T + 8 = _
    rw [s.time]; omega
  · change 2*Fintype.card u.P.Next + _ = _
    rw [Prefix.next_card, s.terminals, hn]
    have := s.jobs
    omega
  · rw [hn, ← s.terminals]
    exact u.P.last_card hb
  · exact u.P.next_uniform hb
  · rw [hw]
    exact u.P.upper hb s.max (le_trans (by omega : 21*b ≤ 7*(3*b))
      (Nat.le_mul_of_pos_right _ (by positivity)))
  · change (reds (u.P.extend hb)).card = _
    rw [reds_next, s.red, s.terminals]
    have h := twice_rooms R (d+1)
    rw [hn] at h
    have := twice_rooms R d
    omega
  · intro t ht
    rw [hw]
    exact (u.P.extend_load hb hu t ht).trans (s.full _ (min_le_right _ _))

theorem specification (d : ℕ) (hb : 0 < b) : Spec R d b (build R d b hb) := by
  induction d generalizing b with
  | zero => exact init_spec R hb
  | succ d ih => exact grow_spec R _ hb (ih (b := 3*b) (by omega))

theorem blue_count (d : ℕ) (hb : 0 < b) :
    (build R d b hb).P.blues.card + rooms R d = Fintype.card R * 3^d := by
  have s := specification R d hb
  rw [Nat.add_comm, ← s.red, color_total, s.terminals]

theorem middle_time (d : ℕ) (hb : 0 < b) (S : Prefix I) :
    (middle R d b hb S).T = 8*d+1+S.T := by
  change (build R d b hb).P.T+1+S.T = _
  rw [(specification R d hb).time]

theorem middle_jobs [Fintype I] (d : ℕ) (hb : 0 < b) :
    2*Fintype.card ((build R d b hb).J ⊕ I) + 5*Fintype.card R =
      7*(Fintype.card R*3^d) + 2*Fintype.card I := by
  rw [Fintype.card_sum]
  have := (specification R d hb).jobs
  omega

theorem middle_left [Fintype I] (d : ℕ) (hb : 0 < b) (S : Prefix I)
    {t : ℕ} (ht : t ≤ 8*d) :
    (middle R d b hb S).input.load t = ((Fintype.card R*(7*b*3^d) : ℕ) : ℚ) := by
  have s := specification R d hb
  rw [← s.time] at ht
  exact ((build R d b hb).P.splice_left_load S ht).trans (s.full _ ht)

theorem middle_right [Fintype I] (d : ℕ) (hb : 0 < b) (S : Prefix I)
    {t : ℕ} (ht : t ≤ S.T) :
    (middle R d b hb S).input.load (8*d+1+t : ℕ) =
      (((Fintype.card R*3^d - rooms R d)*(7*b) : ℕ) : ℚ) + S.input.load t := by
  have s := specification R d hb
  have he : Fintype.card R*3^d - rooms R d = (build R d b hb).P.blues.card := by
    have := blue_count R d hb
    omega
  rw [middle, ← s.time, Prefix.splice_right_load _ S ht, he, Prefix.blueLoad_eq _ s.uniform]

theorem middle_peak [Fintype I] (d : ℕ) (hb : 0 < b) (S : Prefix I)
    (hs : S.input.peak ≤ ((rooms R d * (7*b) : ℕ) : ℚ)) :
    (middle R d b hb S).input.peak = ((Fintype.card R*(7*b*3^d) : ℕ) : ℚ) := by
  have s := specification R d hb
  refine (build R d b hb).P.splice_peak S s.full (fun t _ => ?_)
  rw [Prefix.blueLoad_eq _ s.uniform]
  refine le_trans (add_le_add_right ((S.input.load_le_peak t).trans hs) _) ?_
  have he : (build R d b hb).P.blues.card*(7*b) + rooms R d*(7*b) =
      Fintype.card R*(7*b*3^d) := by
    rw [← Nat.add_mul, blue_count]; ring
  exact_mod_cast he.le

theorem middle_max (d : ℕ) (hb : 0 < b) (S : Prefix I)
    (hs : S.heightBound (7*b*3^d)) : (middle R d b hb S).heightBound (7*b*3^d) := by
  rintro (j|i)
  · exact (specification R d hb).max j
  · exact hs i

end DSA.Hardness.Grid
