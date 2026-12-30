/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinOneSlot
public import DSA.JoinPersistent

@[expose] public section

/-!
# Sharp order for the persistent array

At slot a the active requests are exactly the cells. Their endpoint
orders split into min(a,b) lists and outside heights are two on the
left and three on the right. The increase is between min(a,b)/6 and
9 min(a,b) for the stated divisibility assumptions.
-/

namespace DSA.Join.Grid
open Finset
open scoped Classical

variable {a b : ℕ}

theorem cell_at (i : Job a b) :
    i ∈ (joined a b).live a ↔ ∃ c : Cell a b, i = .inl c := by
  rw [Instance.mem_live,active]
  rcases i with c|p|u <;> simp [first,last]

theorem left_height (i : Job a b) (hi : i ∈ Pivot.side (joined a b) a false) :
    (joined a b).height i = 2 := by
  rw [Pivot.left] at hi
  change ((last i:ℕ):ℚ) ≤ a at hi
  have he : last i ≤ a := by exact_mod_cast hi
  rcases i with c|p|u <;> simp [joined,last,width] at *

theorem right_height (i : Job a b) (hi : i ∈ Pivot.side (joined a b) a true) :
    (joined a b).height i = 3 := by
  rw [Pivot.right] at hi
  change (a:ℚ) < ((first i:ℕ):ℚ) at hi
  have he : a < first i := by exact_mod_cast hi
  rcases i with c|p|u <;> simp [joined,first,width] at *; omega

theorem upper (a b : ℕ) :
    opt (joined a b) - opt (original a b) ≤ 6*(min a b:ℕ)+3 := by
  obtain ⟨f,hf,_⟩ := queue_count a b
  let g : Job a b → ℕ := Sum.elim (fun c => (f c).val) (fun _ => 0)
  have ho : Pivot.Ordered (joined a b) a g := by
    intro i hi j hj he
    obtain ⟨u,rfl⟩ := (cell_at i).mp hi
    obtain ⟨v,rfl⟩ := (cell_at j).mp hj
    exact (hf _ _ (by simp [classify,show f u = f v from Fin.ext he])).2
  have ha (i : Job a b) (hi : i ∈ (joined a b).live a) : g i ∈ range (min a b) := by
    obtain ⟨c,rfl⟩ := (cell_at i).mp hi
    exact mem_range.mpr (f c).isLt
  have hh := opt_le (Pivot.endpoint_orders (by decide : (0:ℚ)<2) (by decide : (0:ℚ)<3)
    left_height right_height ho _ ha)
  rw [(peaks a b).2.1,card_range,max_eq_right (by decide)] at hh
  rw [(peaks a b).2.2]
  push_cast at hh ⊢
  linarith

theorem sharp_array (ha : 3 ∣ a) (hb : 2 ∣ b) (ha' : 0 < a) (hb' : 0 < b) :
    (min a b:ℕ) / (6:ℝ) ≤ opt (joined a b) - opt (original a b) ∧
    opt (joined a b) - opt (original a b) ≤ 9*(min a b:ℕ) := by
  have hh : (1:ℝ) ≤ (min a b:ℕ) := by exact_mod_cast (show 1 ≤ min a b by omega)
  refine ⟨le_trans ?_ (lower ha hb (by omega)),by linarith [upper a b]⟩
  have hp : (0:ℝ) < a + b := by positivity
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have he : ((min a b:ℕ):ℝ) ≤ a := by exact_mod_cast min_le_left a b
  have hf : ((min a b:ℕ):ℝ) ≤ b := by exact_mod_cast min_le_right a b
  linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) b),
    mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg (α := ℝ) a)]

end DSA.Join.Grid
