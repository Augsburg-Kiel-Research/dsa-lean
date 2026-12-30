/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallBand

@[expose] public section

/-!
# Carrying jobs of a single denominator

At level zero the factor is the first component of the factorization.
All higher levels use a binary carry.
-/
namespace DSA.Box.Fine
open Algorithm (Trays Good join sing level blank depth level_le)

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {v : Trays ι}
    {xs ys : List ι} {p z n b : ℕ} {u h : ℚ}

theorem one_band (hp : 8 ≤ p) (hu : 0 < u) (hb : 0 < b) (hb' : b ≤ 4*p) (har : b ≤ 2*z)
    (hd : (ys ++ xs).Nodup) (hg : Good X (u/2^n) ys v)
    (hw : ∀ i ∈ xs, Near p (u/2^n) (X.height i)) :
    let w := lift X (u/2^n) b (accuracy p n) (join v (sing xs))
    Good X (b*(u/2^n)) (ys ++ xs) w ∧ ∀ t,
      amp p n * charge X (b*(u/2^n)) w.groups t + reserveTail p z u (n+1) ≤
      amp p (n+1) * charge X (u/2^n) v.groups t + rate p * amount X xs t +
        reserveTail p z u n := by
  have hwid : 0 < u/2^n := by positivity
  have hxs := singles_spec hw
  obtain ⟨he,hl⟩ := lift_spec hd (hg.join hxs.1 (List.Perm.refl _)) hwid hb
    (accuracy_pos (by omega : 0 < p) n)
  refine ⟨he,fun t => ?_⟩
  let c := charge X (u/2^n) v.groups t
  let a := amount X xs t
  let w := lift X (u/2^n) b (accuracy p n) (join v (sing xs))
  let d := charge X (b*(u/2^n)) w.groups t
  let e := (loss b (accuracy p n):ℚ) * (u/2^n)
  let r := 1 + 2 / (accuracy p n:ℚ)
  have hc : 0 ≤ c := charge_nonneg _ hwid.le _ _
  have ha : 0 ≤ a := amount_nonneg _ _ _
  have hr : 0 ≤ r := by unfold r; positivity
  have hs := zero_le_one.trans (amp_ge p n)
  have hd : d ≤ r * (c + factor p * a) + e :=
    (hl t).trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (show charge X (u/2^n) (join v (sing xs)).groups t ≤ c + factor p * a from
        by rw [show (join v (sing xs)).groups = v.groups ++ singles xs from rfl,charge_append]
           exact add_le_add_right (hxs.2 t) _) hr) _)
  have he' : reserveTail p z u (n+1) + amp p n * e ≤ reserveTail p z u n := tail_loss hp hu hb' har n
  have hscale : amp p n * r ≤ amp p (n+1) := amp_step hp n
  have hmain := mul_le_mul_of_nonneg_right hscale hc
  have hadd := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hscale (show 0 ≤ factor p by unfold factor; positivity)).trans
      (amp_factor hp (n+1))) ha
  change amp p n * d + _ ≤ amp p (n+1) * c + rate p * a + _
  linarith [mul_le_mul_of_nonneg_left hd hs]


def carry (X : Instance ι) (p : ℕ) (h u : ℚ) (z : ℕ) : ℕ → List ι → Trays ι → Trays ι
  | 0, xs, v => lift X (u/2^0) z (accuracy p 0) (join v (sing xs))
  | n+1, xs, v =>
    let q := fun i => decide (level h (X.height i) = n+1)
    let w := lift X (u/2^(n+1)) 2 (accuracy p (n+1)) (join v (sing (xs.filter q)))
    carry X p h u z n (xs.filter fun i => !q i) w

theorem carry_bound (hp : 8 ≤ p) (hu : 0 < u) (hz : 0 < z) (hz' : z ≤ 4*p)
    (n : ℕ) (hd : (ys ++ xs).Nodup) (hg : Good X (u/2^n) ys v)
    (hm : ∀ i ∈ xs, level h (X.height i) ≤ n ∧
      Near p (u/2^level h (X.height i)) (X.height i)) :
    Good X (z*u) (ys ++ xs) (carry X p h u z n xs v) ∧ ∀ t,
      charge X (z*u) (carry X p h u z n xs v).groups t + reserveTail p z u (n+1) ≤
      amp p (n+1) * charge X (u/2^n) v.groups t + rate p * amount X xs t +
        reserveTail p z u 0 := by
  induction n generalizing xs ys v with
  | zero =>
    have hz0 (i : ι) (hi : i ∈ xs) : Near p (u/2^0) (X.height i) := by
      obtain ⟨hc,hj⟩ := hm i hi
      rw [Nat.eq_zero_of_le_zero hc] at hj
      exact hj
    have hh' := one_band (z := z) hp hu hz hz' (by omega) hd hg hz0
    have he : amp p 0 = 1 := by simp [amp]
    rw [carry]
    simpa only [he,one_mul,pow_zero,div_one] using hh'
  | succ n ih =>
    let q := fun i => decide (level h (X.height i) = n+1)
    let now := xs.filter q
    let later := xs.filter (fun i => !q i)
    have hpart : (now ++ later).Perm xs := List.filter_append_perm q xs
    have hw (i : ι) (hi : i ∈ now) : Near p (u/2^(n+1)) (X.height i) := by
      obtain ⟨hin,he⟩ := List.mem_filter.mp hi
      rw [← (show level h (X.height i) = n+1 from of_decide_eq_true he)]
      exact (hm i hin).2
    have hl (i : ι) (hi : i ∈ later) :
        level h (X.height i) ≤ n ∧ Near p (u/2^level h (X.height i)) (X.height i) := by
      obtain ⟨hi',hne⟩ := List.mem_filter.mp hi
      obtain ⟨hj,hij⟩ := hm i hi'
      simp only [q,Bool.not_eq_true',decide_eq_false_iff_not] at hne
      exact ⟨by omega,hij⟩
    have hperm : ((ys ++ now) ++ later).Perm (ys ++ xs) := by
      rw [List.append_assoc]
      exact hpart.append_left _
    have hd' := hperm.nodup_iff.mpr hd
    obtain ⟨he,hstep⟩ := one_band (z := z) hp hu (by decide : 0 < 2) (by omega)
      (by omega) hd'.of_append_left hg hw
    have htwo : 2*(u/2^(n+1)) = u/2^n := by rw [pow_succ]; ring
    rw [Nat.cast_ofNat,htwo] at he hstep
    obtain ⟨hout,hload⟩ := ih hd' he hl
    rw [carry]
    refine ⟨⟨hout.perm.trans hperm,hout.nonempty,hout.inside⟩,fun t => ?_⟩
    rw [amount_split X hpart]
    change charge X (z*u) (carry X p h u z n later
      (lift X (u/2^(n+1)) 2 (accuracy p (n+1)) (join v (sing now)))).groups t + _ ≤ _
    linarith [hload t,hstep t]

def column (X : Instance ι) (p : ℕ) (h u : ℚ) (z : ℕ) (xs : List ι) :=
  carry X p h u z (depth X h xs) xs (blank ι)

theorem column_bound (hp : 8 ≤ p) (hu : 0 < u) (hz : 0 < z) (hz' : z ≤ 4*p)
    (hd : xs.Nodup) (hm : ∀ i ∈ xs, Near p (u/2^level h (X.height i)) (X.height i)) :
    Good X (z*u) xs (column X p h u z xs) ∧ ∀ t,
      charge X (z*u) (column X p h u z xs).groups t ≤
      rate p * amount X xs t + reserveTail p z u 0 := by
  let n := depth X h xs
  have hg : Good X (u/2^n) [] (blank ι) := by constructor <;> simp [blank]
  obtain ⟨hout,hload⟩ := carry_bound (h := h) hp hu hz hz' n
    (show ([] ++ xs).Nodup by simpa) hg (fun i hi => ⟨level_le hi,hm i hi⟩)
  rw [List.nil_append] at hout
  refine ⟨hout,fun t => ?_⟩
  have h₁ := hload t
  have he : charge X (u/2^n) (blank ι).groups t = 0 := by simp [charge,blank]
  rw [he,mul_zero,zero_add] at h₁
  exact (le_add_of_nonneg_right (tail_nonneg hu.le p z (n+1))).trans h₁

end DSA.Box.Fine
