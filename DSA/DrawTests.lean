/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.DrawUnits

@[expose] public section

/-!
# Simultaneous tests at one depth

Tests are specified in physical widths. Each test can read the draw of
every row in the current unit. The number of tests is bounded per unit,
independently of the total number of units and copies.
-/

namespace DSA.Parameters.Trial
open Time Finset Reserve Fixing

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {d : ℕ} {V : Node ι}

abbrev Raw (D : ℕ) := Fin (Draw.samples D)
abbrev Score (D : ℕ) := RowId D → Raw D → ℚ
def ValidScore (f : Score D) : Prop :=
  ∀ r x, 0 ≤ f r x ∧ f r x ≤ 1 / (rows (base D) : ℚ)

def testBound (D : ℕ) := (base D)^(2000 * base D)

structure Bounded (C : ℤ → Finset (Score D)) (U : Finset ℤ) : Prop where
  size : ∀ u ∈ U, (C u).card ≤ testBound D
  valid : ∀ u ∈ U, ∀ f ∈ C u, ValidScore f

noncomputable def testAt (B : Finset (Score D)) (j : Fin (testBound D)) : Score D :=
  if h : j.val < B.toList.length then B.toList[j.val] else 0

theorem testAt_valid {B : Finset (Score D)} (hB : ∀ f ∈ B, ValidScore f)
    (j : Fin (testBound D)) : ValidScore (testAt B j) := by
  unfold testAt
  split
  · exact hB _ (mem_toList.mp (List.getElem_mem _))
  · intro r x
    exact ⟨le_rfl,by change (0 : ℚ) ≤ _; positivity⟩

theorem testAt_surj {B : Finset (Score D)} (hB : B.card ≤ testBound D)
    {f : Score D} (hf : f ∈ B) : ∃ j, testAt B j = f := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (mem_toList.mpr hf)
  exact ⟨⟨i,hi.trans_le (by simpa using hB)⟩,by simp only [testAt,dite_eq_left hi,he]⟩

theorem mean_scale {A : Type} [Fintype A] [Nonempty A] (k : ℚ) (f : A → ℚ) :
    mean (fun z => k * f z) = k * mean f := by
  rw [mean,mean,← mul_sum,mul_div_assoc]

set_option exponentiation.threshold 512

noncomputable def unitKey (T : Trial X D H) (d : ℕ) (V : Node ι)
    (e : ↥(T.units d V)) (r : RowId D) : ↥(T.units d V) :=
  ⟨_,(key_close e r).1⟩

variable {C : ℤ → Finset (Score D)}

noncomputable def unitTests (T : Trial X D H) (d : ℕ) (V : Node ι)
    (C : ℤ → Finset (Score D)) (h : Bounded C (T.units d V)) :
    Fixing.Rows ℚ (RowId D) (Raw D) ↥(T.units d V) ↥(T.units d V) (Fin (testBound D)) where
  scope := scopeOf D
  value e j r x := (rows (base D) : ℚ) * testAt (C e.val) j r (x (T.unitKey d V e r))
  range e j r x := by
    have hp : (0 : ℚ) < rows (base D) := Nat.cast_pos.mpr (rows_pos T.large)
    obtain ⟨hl,hu⟩ := testAt_valid (h.valid e.val e.property) j r (x (T.unitKey d V e r))
    exact ⟨mul_nonneg hp.le hl,(le_div_iff₀' hp).mp hu⟩
  local_value e j r x y he := by
    rw [he (T.unitKey d V e r) (mem_filter.mpr ⟨mem_univ _,(key_close e r).2⟩)]

noncomputable def byPeriod (T : Trial X D H) (d : ℕ) (V : Node ι)
    (x : ↥(T.units d V) → RowId D → Raw D) (r : RowId D) (P : Finset ℚ) : Raw D :=
  if h : T.key d V P ∈ T.units d V then x ⟨_,h⟩ r else ⟨0,Draw.samples_pos _⟩

theorem byPeriod_unit (e : ↥(T.units d V)) (r : RowId D)
    (x : ↥(T.units d V) → RowId D → Raw D) :
    T.byPeriod d V x r (T.unitPeriod d V e.val r) = x (T.unitKey d V e r) r := by
  rw [byPeriod,dite_eq_left (key_close e r).1]
  rfl

theorem test_mean (h : Bounded C (T.units d V)) (e : ↥(T.units d V)) (j : Fin (testBound D))
    (r : RowId D) :
    mean ((T.unitTests d V C h).value e j r) =
      (rows (base D) : ℚ) * mean (testAt (C e.val) j r) :=
  (coordinate_mean (T.unitKey d V e r) (fun u => (rows (base D) : ℚ) * testAt (C e.val) j r u)).trans
    (mean_scale _ (testAt (C e.val) j r))

theorem fix_copy (h : Bounded C (T.units d V)) :
    ∃ z : RowId D → Finset ℚ → Raw D, ∀ u ∈ T.units d V, ∀ f ∈ C u,
      (∑ r, f r (z r (T.unitPeriod d V u r))) ≤
        (∑ r, mean (f r)) + 1 / (base D : ℚ)^120 := by
  have hd := T.large
  have hb := base_large hd
  have he : Fintype.card (RowId D) = (base D)^400 := Fintype.card_fin _
  obtain ⟨x,hx⟩ := (T.unitTests d V C h).simultaneous (S := base D) (by omega) he
    (scope_size hd) (scope_dep hd) (Fintype.card_fin _).le
  refine ⟨T.byPeriod d V x,fun u hu f hf => ?_⟩
  obtain ⟨j,rfl⟩ := testAt_surj (h.size u hu) hf
  let e : ↥(T.units d V) := ⟨u,hu⟩
  have hc := (abs_lt.mp (hx e j)).2
  simp only [test_mean] at hc
  simp only [unitTests,← byPeriod_unit,← mul_sum,Fintype.card_fin] at hc
  have hp : (0 : ℚ) < rows (base D) := Nat.cast_pos.mpr (rows_pos hd)
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_add]
  exact (sub_le_iff_le_add'.mp hc.le)

end DSA.Parameters.Trial
