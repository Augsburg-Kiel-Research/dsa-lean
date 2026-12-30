/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.AddressLayout

@[expose] public section

/-!
# Explicit reservations

Rounding both coordinates upward stays inside the envelope. A reservation
on a coarser grid can be encoded exactly on the finest grid. If it touches
any cell on a finer grid in positive width it contains that whole cell.
-/
namespace DSA.Address
open Parameters Reserve.Scales

variable {D S j k : ℕ} {u h y : ℚ}

def Aligned (S j : ℕ) (u : ℚ) := ∃ i : ℕ, u = (i : ℚ) * w S j

theorem Aligned.finer (hu : Aligned S j u) (hjk : j ≤ k) : Aligned S k u := by
  obtain ⟨i,rfl⟩ := hu
  obtain ⟨m,hm⟩ : count S j ∣ count S k :=
    mul_dvd_mul_left _ (pow_dvd_pow _ hjk)
  refine ⟨i*m,?_⟩
  have hm0 : m ≠ 0 ∨ S = 0 := by
    by_cases hs : S = 0
    · exact Or.inr hs
    · left
      intro he
      have hp := count_pos (Nat.pos_of_ne_zero hs) k
      rw [hm,he,mul_zero] at hp
      omega
  rcases hm0 with hm0 | rfl
  · have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm0
    simp only [w,hm,Nat.cast_mul,one_div,mul_inv_rev]
    rw [← mul_assoc,mul_assoc (i : ℚ) (m : ℚ),mul_inv_cancel₀ hm',mul_one]
  · simp [w,count,rows]

theorem Aligned.cut_exists (hd : 1024 ≤ D) (hu : Aligned (base D) j u)
    (hj : j ≤ D+1) (hle : u ≤ 1) : ∃ c : Cut D, cut c = u := by
  obtain ⟨i,rfl⟩ := hu.finer hj
  have hp := count_pos (base_pos hd) (D+1)
  rw [w,← mul_div_assoc,mul_one,div_le_one (by positivity)] at hle
  exact ⟨⟨i,Nat.lt_succ_of_le (by exact_mod_cast hle)⟩,rfl⟩

theorem Aligned.outside (hs : 0 < S) (hu : Aligned S j u) (i : ℕ) :
    u ≤ i * w S j ∨ (i : ℚ) * w S j + w S j ≤ u := by
  obtain ⟨m,rfl⟩ := hu
  rcases le_or_gt m i with h | h
  · exact Or.inl (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (w_pos hs j).le)
  · rw [← add_one_mul]
    exact Or.inr (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show i + 1 ≤ m from h)) (w_pos hs j).le)

theorem covers (hd : 1024 ≤ D) {u : Fixed D}
    (hl : Aligned (base D) j (cut u.1)) (hr : Aligned (base D) j (cut u.2))
    (c : Cell D) (hj : j ≤ c.1.val) (h₁ : cut u.1 < bottom c + cellWidth c)
    (h₂ : bottom c < cut u.2) : cut u.1 ≤ bottom c ∧ bottom c + cellWidth c ≤ cut u.2 :=
  ⟨((hl.finer hj).outside (base_pos hd) c.2.val).resolve_right (not_le.mpr h₁),
    ((hr.finer hj).outside (base_pos hd) c.2.val).resolve_left (not_le.mpr h₂)⟩

def up (w x : ℚ) : ℚ := (⌈x / w⌉₊ : ℚ) * w

theorem up_spec {w x : ℚ} (hw : 0 < w) (hx : 0 ≤ x) :
    x ≤ up w x ∧ up w x < x + w := by
  refine ⟨(div_le_iff₀ hw).mp (Nat.le_ceil _),?_⟩
  have hh := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hx hw.le)) hw
  rwa [add_mul,div_mul_cancel₀ _ hw.ne',one_mul] at hh

structure Reserves (D j : ℕ) (y h : ℚ) (u : Fixed D) : Prop where
  eligible : legal h (.inr u)
  left : y ≤ cut u.1
  right : cut u.2 ≤ y + enlargement D * h
  lower_grid : Aligned (base D) j (cut u.1)
  upper_grid : Aligned (base D) j (cut u.2)

theorem reserve (hd : 1024 ≤ D) (hj : j ≤ D+1) (hy : 0 ≤ y)
    (hh : band (base D) j ≤ h) (ht : y + enlargement D * h ≤ 1) :
    ∃ u, Reserves D j y h u := by
  let s := base D
  let W := w s j
  have hs : 0 < s := base_pos hd
  have hw : 0 < W := w_pos hs _
  have hh' : 2*(s : ℚ)*W ≤ h := hh
  have hp : 0 < h := lt_of_lt_of_le (by positivity) hh'
  have he : 2*W ≤ error D * h := by
    change 2*W ≤ (1/(s:ℚ))*h
    rw [one_div, ← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨hy₁,hy₂⟩ := up_spec hw hy
  obtain ⟨hh₁,hh₂⟩ := up_spec hw hp.le
  have htop : up W y + up W h ≤ y + enlargement D * h := by
    rw [enlargement]
    linarith
  have hu : Aligned s j (up W y) := ⟨_,rfl⟩
  have hv : Aligned s j (up W y + up W h) :=
    ⟨⌈y/W⌉₊ + ⌈h/W⌉₊,by rw [Nat.cast_add,add_mul]; rfl⟩
  obtain ⟨l,hl⟩ := hu.cut_exists hd hj (by linarith)
  obtain ⟨r,hr⟩ := hv.cut_exists hd hj (htop.trans ht)
  have hc : band (base D) (D+1) ≤ h := le_trans
    (mul_le_mul_of_nonneg_left (w_anti hs hj) (by positivity)) hh
  refine ⟨(l,r),⟨hc,?_⟩,?_,?_,?_,?_⟩ <;> simp only [hl,hr]
  · exact add_le_add_right hh₁ _
  · exact hy₁
  · exact htop
  · exact hu
  · exact hv

end DSA.Address
