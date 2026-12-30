/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.PrefixPlace

@[expose] public section

/-!
# The intended placement of the terminal requests

The index equals the number of whole blocks below the request. At
each division the new indices are 3n, 3n+1 and 3n+2, so parity still
determines the color. This also fixes the addresses for the suffix.
-/

namespace DSA.Hardness.Prefix
open Spacing.Division (Kind offset)
open Spacing.Division.Kind

variable {J : Type} (P : Prefix J) {a K w N : ℕ}

def Grid (w : ℕ) (y : J → ℕ) : Prop :=
  ∀ j : P.Last, ∃ n : ℕ, y j.val = n*w ∧ (P.red j.val = true ↔ n%2 = 0)

def heightBound (w : ℕ) : Prop := ∀ j, P.height j ≤ w

theorem head_grid (h : ℕ) (ha : 0 < a) :
    (head h ha).Grid (7*a) (fun j => Head.Timed.home j * a) := by
  rintro ⟨j,hj⟩
  change Head.Timed.stop j = 5*h+1 at hj
  change ∃ n, Head.Timed.home j * a = n * (7*a) ∧
    (decide (Head.Timed.tag j ≠ .blue) = true ↔ n%2 = 0)
  rcases j with u | i | ⟨i,k⟩
  · exact ⟨0,by simp [Head.Timed.home],by simp [Head.Timed.tag]⟩
  · simp only [Head.Timed.stop] at hj; omega
  · cases k <;> simp only [Head.Timed.stop,Head.Timed.death] at hj <;> try omega
    · refine ⟨2*i.val, ?_, ?_⟩
      · simp only [Head.Timed.home,offset]; ring
      · simp [Head.Timed.tag]
    · refine ⟨2*i.val+2, ?_, ?_⟩
      · simp only [Head.Timed.home,offset]; ring
      · simp only [Head.Timed.tag, ne_eq, reduceCtorEq, not_false_eq_true,
          decide_true, true_iff]; omega
    · refine ⟨2*i.val+1, ?_, ?_⟩
      · simp only [Head.Timed.home,offset]; ring
      · simp [Head.Timed.tag]

theorem extend_grid (ha : 0 < a) {y : J → ℕ} (hy : P.Grid (21*a) y) :
    (P.extend ha).Grid (7*a) (P.home a y) := by
  rintro ⟨j,hj⟩
  rcases j with j | ⟨j,⟨k,hk⟩⟩
  · have := P.old_times j
    change P.nextStop j = P.T + 8 + 1 at hj
    omega
  · obtain ⟨n,hn,hred⟩ := hy j
    have := P.phase j.val
    change P.pieceStop j.val ⟨k,hk⟩ = P.T+8+1 at hj
    change ∃ p, y j.val + offset k * a = p * (7*a) ∧
      (P.nextRed j.val ⟨k,hk⟩ = true ↔ p%2 = 0)
    rw [hn]
    cases k <;> simp [pieceStop,persistent,leaving] at hj <;> try contradiction
    all_goals try omega
    · refine ⟨3*n,?_,?_⟩
      · simp only [offset]; ring
      · simp [nextRed,hred]; omega
    · refine ⟨3*n+2,?_,?_⟩
      · simp only [offset]; ring
      · simp [nextRed,hred]; omega
    · refine ⟨3*n+1,?_,?_⟩
      · simp only [offset]; ring
      · simp only [nextRed,ite_true,Bool.not_eq_true']
        rw [← Bool.not_eq_true, hred]
        omega

theorem upper (ha : 0 < a) {w : ℕ} (hw : P.heightBound w) (hb : 21*a ≤ w) :
    (P.extend ha).heightBound w := by
  rintro (j | ⟨j,⟨k,hk⟩⟩)
  · exact hw j
  · have hs : Spacing.Division.size k ≤ 21 := by cases k <;> decide
    exact (Nat.mul_le_mul_right a hs).trans hb

/-- Every grid position is occupied once. No choice of a particular
permutation of the terminal requests is required for the grid proof. -/
theorem addresses [Fintype J] (hw : 0 < w) (hu : P.Uniform w)
    (hc : Fintype.card P.Last = N) {y : J → ℕ} (hg : P.Grid w y)
    (hf : P.input.Fits (fun j => (y j : ℝ)) ((N*w : ℕ) : ℝ)) :
    ∃ e : P.Last ≃ Fin N, ∀ j, y j.val = (e j).val*w ∧
      (P.red j.val = true ↔ (e j).val%2 = 0) := by
  choose n hn hr using hg
  have bound (j : P.Last) : n j < N := by
    have top := hf.top j.val
    rw [P.integral j.val, Rat.cast_natCast, hn j, hu j] at top
    have le : n j*w+w ≤ N*w := by exact_mod_cast top
    rw [← Nat.succ_mul] at le
    exact Nat.le_of_mul_le_mul_right le hw
  let f (j : P.Last) : Fin N := ⟨n j, bound j⟩
  have hi : Function.Injective f := by
    intro i j he
    have eq : n i = n j := congrArg Fin.val he
    by_contra hnij
    have sep := hf.sep i.val j.val (fun h => hnij (Subtype.ext h))
      (P.input.meet_of_active ((P.active_iff _ _).mpr (P.parent_alive i))
        ((P.active_iff _ _).mpr (P.parent_alive j)))
    rw [P.integral _, P.integral _, Rat.cast_natCast, Rat.cast_natCast, hu i, hu j,
      hn i, hn j, eq] at sep
    have pos : (0 : ℝ) < w := by exact_mod_cast hw
    exact (not_le_of_gt (lt_add_of_pos_right _ pos)) (sep.elim id id)
  have he : Fintype.card P.Last = Fintype.card (Fin N) := by rw [hc,Fintype.card_fin]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,he⟩),
    fun j => ⟨hn j,hr j⟩⟩

end DSA.Hardness.Prefix
