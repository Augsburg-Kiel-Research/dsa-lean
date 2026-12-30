/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangePath

@[expose] public section

/-!
# Exact area accounting for finite endpoint sets

We evaluate step functions on half-open elementary segments. Only
linearity, monotonicity and the length of a covered interval are used.
-/
namespace DSA.Batch.Change.Area
open Finset
open scoped Classical
noncomputable section

variable {S : Finset ℝ} {a b H : ℝ}

def next (S : Finset ℝ) (x : ℝ) :=
  if hn : (S.filter fun y => x < y).Nonempty then
    (S.filter fun y => x < y).min' hn else x

theorem upper (S : Finset ℝ) (x : ℝ) : x ≤ next S x := by
  unfold next
  split
  · rename_i hn
    exact (mem_filter.mp (min'_mem _ hn)).2.le
  · exact le_rfl

theorem step (hb : b ∈ S) (h : a < b) : next S a ∈ S ∧ a < next S a ∧ next S a ≤ b := by
  have hn : (S.filter fun y => a < y).Nonempty := ⟨b,mem_filter.mpr ⟨hb,h⟩⟩
  rw [next,dite_eq_left hn]
  exact ⟨(mem_filter.mp (min'_mem _ hn)).1,(mem_filter.mp (min'_mem _ hn)).2,
    min'_le _ _ (mem_filter.mpr ⟨hb,h⟩)⟩

def cells (S : Finset ℝ) (a b : ℝ) := S.filter fun x => a ≤ x ∧ x < b

theorem telescope (ha : a ∈ S) (hb : b ∈ S) (h : a ≤ b) :
    ∑ x ∈ cells S a b, (next S x - x) = b-a := by
  suffices ∀ n : ℕ, ∀ a ∈ S, a ≤ b → (cells S a b).card < n →
      ∑ x ∈ cells S a b, (next S x - x) = b-a from this _ a ha h (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro a _ _ hh; omega
  | succ n ih =>
    intro a ha h hh
    rcases h.eq_or_lt with rfl|hl
    · have he : cells S a a = ∅ := by
        ext x
        simp [cells]
      simp [he]
    obtain ⟨hm,h₁,h₂⟩ := step hb hl
    have hc : a ∈ cells S a b := mem_filter.mpr ⟨ha,le_rfl,hl⟩
    have he : (cells S a b).erase a = cells S (next S a) b := by
      ext x
      simp only [cells,mem_erase,mem_filter]
      constructor
      · rintro ⟨hne,hx,hax,hxb⟩
        exact ⟨hx,(step hx (lt_of_le_of_ne hax hne.symm)).2.2,hxb⟩
      · rintro ⟨hx,hx',hxb⟩
        exact ⟨(h₁.trans_le hx').ne',hx,h₁.le.trans hx',hxb⟩
    have hlt : (cells S (next S a) b).card < n := by
      rw [← he]
      have := card_erase_add_one hc
      omega
    rw [← sum_erase_add _ _ hc,he,ih _ hm h₂ hlt]
    ring

def area (S : Finset ℝ) (H : ℝ) (f : ℝ → ℝ) :=
  ∑ x ∈ cells S 0 H, (next S x-x)*f x

variable {f g : ℝ → ℝ}

theorem mono (h : ∀ x, 0 ≤ x → x < H → f x ≤ g x) :
    area S H f ≤ area S H g :=
  sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
    (h x (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2) (sub_nonneg.mpr (upper _ _))

theorem add (S : Finset ℝ) (H : ℝ) (f g : ℝ → ℝ) :
    area S H (fun x => f x + g x) = area S H f + area S H g := by
  simp only [area,mul_add,sum_add_distrib]

theorem sum {α : Type} (S : Finset ℝ) (H : ℝ) (I : Finset α) (f : α → ℝ → ℝ) :
    area S H (fun x => ∑ i ∈ I, f i x) = ∑ i ∈ I, area S H (f i) := by
  simp only [area,mul_sum]
  exact sum_comm

theorem constant (h₀ : 0 ∈ S) (hH : H ∈ S) (h : 0 ≤ H) (u : ℝ) :
    area S H (fun _ => u) = H*u := by
  rw [area,← sum_mul,telescope h₀ hH h,sub_zero]

def covers (a w x : ℝ) := a ≤ x ∧ x < a+w

theorem band {w : ℝ} (ha : a ∈ S) (hb : a+w ∈ S) (hl : 0 ≤ a)
    (hw : 0 ≤ w) (hu : a+w ≤ H) (u : ℝ) :
    area S H (fun x => if covers a w x then u else 0) = w*u := by
  have he : (cells S 0 H).filter (covers a w) = cells S a (a+w) := by
    ext x
    simp only [cells,mem_filter,covers]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hl.trans h.2.1,h.2.2.trans_le hu⟩,h.2⟩⟩
  unfold area
  simp only [mul_ite,mul_zero]
  rw [← sum_filter,he,← sum_mul,telescope ha hb (by linarith)]
  ring

end
end DSA.Batch.Change.Area
