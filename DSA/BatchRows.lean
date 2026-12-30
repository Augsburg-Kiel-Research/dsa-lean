/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchComparison

@[expose] public section

/-!
# Placing equal-height batches inside the enlarged rectangles
-/
namespace DSA.Batch
open Finset
open scoped Classical

variable {ι β ρ : Type} [Fintype β] [Fintype ρ] [DecidableEq ρ]
variable {X : Instance ι} {S : Finset ι} {W H Z a V : ℝ}

omit [Fintype ρ] in
theorem pack_rows (Y : Instance β) (f : β → Option ρ) (r : Option ρ) {C : ℝ} (hv : 0 < V)
    (hu : ∀ t, ((assigned Y f r t).card:ℝ)*V ≤ C) :
    ∃ z : β → ℝ, (∀ b, f b = r → 0 ≤ z b ∧ z b + V ≤ C) ∧
      ∀ b c, f b = r → f c = r → b ≠ c → Y.Meet b c → Separate (z b) V (z c) V := by
  let T := univ.filter fun b => f b = r
  let k := ⌊C/V⌋₊
  have hC : 0 ≤ C := (mul_nonneg (Nat.cast_nonneg _) hv.le).trans (hu 0)
  have hk : (k:ℝ)*V ≤ C := (le_div_iff₀ hv).mp (Nat.floor_le (div_nonneg hC hv.le))
  have hs (t : ℚ) : (T.filter fun b => Y.Active b t).card ≤ k := by
    have he : T.filter (fun b => Y.Active b t) = assigned Y f r t := by
      ext i
      simp [T,assigned,and_comm]
    rw [he]
    exact Nat.le_floor ((le_div_iff₀ hv).mpr (hu t))
  obtain ⟨c,hc,hn⟩ := Y.coloring T k hs
  have he (b : β) (hb : f b = r) : b ∈ T := mem_filter.mpr ⟨mem_univ _,hb⟩
  have hlt (i j : ℕ) (h : i < j) : (i:ℝ)*V + V ≤ j*V := by
    rw [show (i:ℝ)*V + V = (i+1)*V by ring]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hv.le
  refine ⟨fun b => (c b:ℝ)*V,fun b hb => ⟨by positivity,(hlt _ _ (hc _ (he b hb))).trans hk⟩,?_⟩
  intro b d hb hd hne hm
  exact (lt_or_gt_of_ne (hn _ (he _ hb) _ (he _ hd) hne hm)).imp (hlt _ _) (hlt _ _)

theorem Separate.enlarge {x y h k p q : ℝ} (hxy : Separate x h y k) (ha : 0 ≤ a)
    (hp : p ≤ a*h) (hq : q ≤ a*k) : Separate (a*x) p (a*y) q := by
  have aux {x h y p : ℝ} (hx : x+h ≤ y) (hu : p ≤ a*h) : a*x+p ≤ a*y :=
    (add_le_add_right hu _).trans (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hx ha)
  exact hxy.imp (fun h => aux h hp) (fun h => aux h hq)

theorem Separate.inside {x y h k p q u v : ℝ} (hxy : Separate x h y k)
    (hp : 0 ≤ p ∧ p+u ≤ h) (hq : 0 ≤ q ∧ q+v ≤ k) :
    Separate (x+p) u (y+q) v := by
  rcases hxy with h | h
  · exact Or.inl (by linarith [hp.2,hq.1])
  · exact Or.inr (by linarith [hq.2,hp.1])

namespace Comparison
variable (C : Comparison X S W H Z ρ)
omit [DecidableEq ρ]

theorem within (ha : 0 ≤ a) (r : Option ρ) :
    0 ≤ C.base a r ∧ C.base a r + C.cap a r ≤ (1+3*a)*(H+Z) := by
  have hh := zero_le_one.trans C.height
  have hz := C.cost
  have hz' := mul_nonneg ha hz
  have hp := mul_nonneg ha hh
  cases r with
  | none => rw [base,cap]; constructor <;> first | positivity | linarith
  | some r =>
    rw [base,cap]
    have hb := (C.valid r).1
    have he := mul_le_mul_of_nonneg_left (C.valid r).2 (by positivity : 0 ≤ 1+2*a)
    exact ⟨by positivity,by linarith⟩

theorem distinct (ha : 0 ≤ a) (r s : Option ρ) (hne : r ≠ s) (t : ℚ)
    (hr : ∀ z, r = some z → (C.windows z).live t)
    (hs : ∀ z, s = some z → (C.windows z).live t) :
    Separate (C.base a r) (C.cap a r) (C.base a s) (C.cap a s) := by
  have hb (j : ρ) : C.base a (some j) + C.cap a (some j) ≤ C.base a none := by
    rw [base,cap,base,← mul_add]
    exact mul_le_mul_of_nonneg_left (C.valid j).2 (by positivity)
  match r,s with
  | none,none => exact (hne rfl).elim
  | some r,none => exact .inl (hb r)
  | none,some s => exact .inr (hb s)
  | some r,some s =>
    exact (C.apart r s (fun h => hne (congrArg some h)) _ (hr _ rfl) (hs _ rfl)).enlarge
      (by positivity : 0 ≤ 1+2*a) le_rfl le_rfl

end Comparison
end DSA.Batch
