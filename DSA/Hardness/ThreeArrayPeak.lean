/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ThreeArrayLoad
public import DSA.Hardness.Heights

@[expose] public section

/-!
## The test interval and the peak

All walls remain live during every test slot and contribute 10m to
the load. Restricting any integral packing to this interval gives
exactly the strip required for scanning gaps.
-/

namespace DSA.Hardness.Three.Array
open Finset Spacing

variable {u m D : ℕ} {I : Type} (S : Prefix I) (hu : 0 < u)

theorem slots : (tape u hu S).T+1 = S.T+1 + 4*u+2 := by
  change afterTests u S + 2*u + 1 = _
  unfold afterTests beginTests
  omega

theorem wall_test (c : Cell u) (t : ℕ) (ht : t ≤ S.T) :
    (tape u hu S).Active (wall c) (beginTests u+t) := by
  rw [wall_active]
  unfold afterTests beginTests
  omega

theorem active_test_slot (t : ℕ) (ht : t ≤ S.T) (j : Job u I) :
    (tape u hu S).Active j (beginTests u+t) ↔
      (∃ c, j = wall c) ∨ ∃ i, j = test i ∧ S.Active i t := by
  have early : beginTests u+t < afterTests u S := by unfold afterTests; omega
  rcases j with b | c | x | i | x | b | x
  · rw [show Sum.inl b = (initial b : Job u I) from rfl,initial_active]
    simp [initial, wall, test, beginTests]
    omega
  · exact iff_of_true (wall_test S hu c t ht) (.inl ⟨c,rfl⟩)
  · change (tape u hu S).Active (temp x) _ ↔ _
    rw [temp_active]
    simp [wall,test,beginTests]
    omega
  · change (tape u hu S).Active (test i) _ ↔ _
    rw [test_active]
    simp [wall,test]
  · change (tape u hu S).Active (late x) _ ↔ _
    rw [late_active]
    simp [wall,test]
    omega
  · change (tape u hu S).Active (final b) _ ↔ _
    rw [final_active]
    simp [wall,test]
    omega
  · change (tape u hu S).Active (edge x) _ ↔ _
    rw [edge_active]
    simp [wall,test]
    omega

section Counts
variable [Fintype I]

theorem test_load (hm : m = 2*u^2) (t : ℕ) (ht : t ≤ S.T) :
    (tape u hu S).input.load (beginTests u+t : ℕ) =
      ((10*m : ℕ) : ℚ) + S.input.load t := by
  rw [Prefix.load_nat, Prefix.load_nat, ← Nat.cast_add, Nat.cast_inj]
  simp only [Instance.live, sum_filter, Prefix.active_iff, Fintype.sum_sum_type,
    active_test_slot S hu t ht, wall, test, Sum.inr.injEq, Sum.inl.injEq,
    reduceCtorEq, exists_false, or_false, false_or, false_and, exists_eq',
    ite_false, ite_true, sum_const_zero, add_zero, zero_add]
  change (∑ _ : Cell u, (5 : ℕ)) + _ = _
  rw [sum_const,card_univ,cell_card,← hm,smul_eq_mul,Nat.mul_assoc,Nat.mul_comm m 5,
    ← Nat.mul_assoc]
  congr 1
  apply sum_congr rfl
  intro i _
  have act : (tape u hu S).input.Active (test i) (beginTests u+t : ℕ) ↔ S.Active i t :=
    ((tape u hu S).active_iff _ _).trans (test_active S hu i t)
  by_cases a : S.Active i t
  · rw [ite_eq_left a]
    exact ite_eq_left (act.mpr a)
  · rw [ite_eq_right a]
    exact ite_eq_right (mt act.mp a)

theorem peak (hm : m = 2*u^2) (hs : S.input.peak ≤ ((22*m : ℕ) : ℚ)) :
    (tape u hu S).input.peak = ((32*m : ℕ) : ℚ) := by
  have bottom := (tape u hu S).input.load_le_peak ((0 : ℕ) : ℚ)
  rw [rows_full S hu 0 (Nat.zero_le _), ← hm] at bottom
  refine le_antisymm ?_ bottom
  obtain ⟨t,ht,eq⟩ := (tape u hu S).peak_at_slot
  change t ≤ afterTests u S+2*u at ht
  rw [eq]
  by_cases r : t ≤ 2*u
  · rw [rows_full S hu t r, ← hm]
  by_cases l : afterTests u S ≤ t
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [columns_full S hu i (by omega), ← hm]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show beginTests u ≤ t from by
    unfold beginTests; omega)
  rw [test_load S hu hm i (by unfold afterTests at l; omega)]
  exact (add_le_add_right ((S.input.load_le_peak _).trans hs) _).trans_eq
    (by rw [← Nat.cast_add, ← add_mul])

theorem heights (hs : ∀ i, 5 ≤ S.height i ∧ S.height i ≤ 6) :
    (tape u hu S).heights = {5,6,32} := by
  ext n
  simp only [Prefix.mem_heights, mem_insert, mem_singleton]
  constructor
  · rintro ⟨(b | c | x | i | x | b | x),rfl⟩
    · exact .inr (.inr rfl)
    · exact .inl rfl
    · simp [tape,height,small]; split <;> simp
    · change S.height i = 5 ∨ S.height i = 6 ∨ S.height i = 32
      have := hs i
      omega
    · simp [tape,height,small]; split <;> simp
    · exact .inr (.inr rfl)
    · simp [tape,height,edgeSize]; split <;> simp_all
  · rintro (rfl | rfl | rfl)
    · exact ⟨edge (false,0),rfl⟩
    · exact ⟨edge (false,2),rfl⟩
    · exact ⟨initial (corner hu),rfl⟩

end Counts

def wallSet (y : Job u I → ℕ) := univ.image (fun c => y (wall c))

variable {S hu} {y : Job u I → ℕ}

theorem strip (hm : m = 2*u^2) (hp : (tape u hu S).Packed y (32*m+D)) :
    Strip S m D (wallSet y) (y ∘ test) := by
  have apart (c d : Cell u) (ne : c ≠ d) :
      Separate (y (wall c)) 5 (y (wall d)) 5 :=
    hp.apart (wall_test S hu c 0 (Nat.zero_le _)) (wall_test S hu d 0 (Nat.zero_le _))
      (by simpa [wall] using ne)
  have inj : Function.Injective (fun c => y (wall c)) := by
    intro c d eq
    by_contra ne
    have := apart c d ne
    change y (wall c) = y (wall d) at eq
    unfold Separate at this
    omega
  constructor
  · rw [wallSet, card_image_of_injective _ inj, card_univ, cell_card, ← hm]
  · intro b hb
    obtain ⟨c,_,rfl⟩ := mem_image.mp hb
    exact hp.top_nat (wall c)
  · intro b hb b' hb' ne
    obtain ⟨c,_,rfl⟩ := mem_image.mp hb
    obtain ⟨d,_,rfl⟩ := mem_image.mp hb'
    exact apart c d (fun e => ne (by rw [e]))
  · refine ⟨hp.nonneg, fun i => hp.bottom (test i), fun i => hp.top (test i), ?_⟩
    intro i j ne meet
    have mt : (tape u hu S).input.Meet (test i) (test j) := by
      simpa [Prefix.input, Instance.Meet, tape, start, stop, test] using meet
    exact hp.sep (test i) (test j) (by simpa [test] using ne) mt
  · intro i b hb
    obtain ⟨c,_,rfl⟩ := mem_image.mp hb
    have hi := (test_active S hu i (S.start i)).mpr ⟨le_rfl,S.valid i⟩
    have hw := wall_test S hu c _ (Nat.le_of_lt_succ ((S.valid i).trans_le (S.endBy i)))
    exact hp.apart hi hw (by simp [test,wall])

end DSA.Hardness.Three.Array
