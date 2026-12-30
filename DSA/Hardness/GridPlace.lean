/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.GridPlaceUnits
public import DSA.Hardness.GridTimePeak

@[expose] public section

/-!
## Extending an intended middle placement to the full array

The initial parents occupy the middle halves of the original blocks.
Later middle requests can occupy any space avoiding the persistent
walls. Only the parents can coexist with unprocessed initial blocks.
-/

namespace DSA.Hardness.Grid
open Spacing Three.Array.Tour

variable {u a : ℕ} {I : Type} {S : Prefix I}
  (hu : 0 < u) (ha : 0 < a) (P : Middle u a S) {y : I → ℕ}

namespace Placement

def address (u a : ℕ) (y : I → ℕ) : Job u I → ℕ
  | .inl b => first b * a
  | .inr (.inl c) => patch c true * a
  | .inr (.inr (.inl i)) => y i
  | .inr (.inr (.inr (.inl c))) => patch c false * a
  | .inr (.inr (.inr (.inr (.inl f)))) => last f * a
  | .inr (.inr (.inr (.inr (.inr k)))) => outer u k * a

include hu in
theorem top (hp : S.Packed y (4*(2*u^2)*a)) (i : Job u I) :
    address u a y i + height a S i ≤ 4*(2*u^2)*a := by
  rcases i with b | c | i | c | f | k
  · exact scale_top a (first_top b)
  · simpa only [one_mul, address, height] using scale_top a (patch_top c true)
  · exact hp.top_nat i
  · simpa only [one_mul, address, height] using scale_top a (patch_top c false)
  · exact scale_top a ((last_top f).trans (Nat.sub_le _ _))
  · exact scale_top a (outer_top hu k)

private def kind : Job u I → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr (.inl _))) => 3
  | .inr (.inr (.inr (.inr (.inl _)))) => 4
  | .inr (.inr (.inr (.inr (.inr _)))) => 5

private theorem first_parent
    (hx : ∀ b, y (P.parent b).val = (4*index b+1)*a)
    (b : Block u) (i : I) (early : issue P i < b.1.val+1) :
    Separate (first b*a) (4*a) (y i) (S.height i) := by
  have zero : S.start i = 0 := by
    by_contra h
    simp only [issue, dite_eq_right h] at early
    have := b.1.isLt
    omega
  obtain ⟨d,hd⟩ := P.parent.surjective ⟨i,zero⟩
  have e : (P.parent d).val = i := congrArg Subtype.val hd
  rw [← e,issue_parent] at early
  rw [← e,hx,P.size]
  have ne : b ≠ d := by rintro rfl; omega
  apply scale
  have := first_pair b d ne
  unfold Separate first at *
  omega

include hu in
private theorem oriented (hp : S.Packed y (4*(2*u^2)*a))
    (hx : ∀ b, y (P.parent b).val = (4*index b+1)*a)
    (hw : ∀ i (c : Cell u), Separate (y i) (S.height i) (patch c true * a) a)
    (i j : Job u I) (ne : i ≠ j) (ord : kind i ≤ kind j)
    (meet : start P i < stop u S j ∧ start P j < stop u S i) :
    Separate (address u a y i) (height a S i) (address u a y j) (height a S j) := by
  have after : afterTests u S = 2*u + (S.T+1) := rfl
  rcases i with b | c | i | d | f | k <;> rcases j with b' | c' | j | d' | f' | k'
  all_goals simp only [kind] at ord
  all_goals try (exfalso; revert ord; decide)
  all_goals simp only [start, stop] at meet
  all_goals simp only [address, height]
  · exact scale a (first_pair b b' (by simpa using ne))
  · have h : b.1 ≠ c'.1 := by intro e; have := congrArg Fin.val e; omega
    simpa only [one_mul] using scale a (first_patch b c' true h)
  · exact first_parent P hx b j meet.2
  · omega
  · omega
  · omega
  · simpa only [one_mul] using scale a (patch_pair c c' true true (.inl (by simpa using ne)))
  · exact (hw j c).symm
  · simpa only [one_mul] using scale a (patch_pair c d' true false (.inr (by decide)))
  · have h : c.2 ≠ f'.val.1 := by intro e; have := congrArg Fin.val e; omega
    simpa only [one_mul] using scale a (patch_last c true f' h)
  · simpa only [one_mul] using scale a (patch_outer c true k' (by omega))
  · have ij := (issue_lt P i _ (Nat.zero_lt_of_lt (S.valid j))).mp meet.1
    have ji := (issue_lt P j _ (Nat.zero_lt_of_lt (S.valid i))).mp meet.2
    exact hp.apart (t := max (S.start i) (S.start j))
      ⟨le_max_left .., max_lt (S.valid i) ji⟩
      ⟨le_max_right .., max_lt ij (S.valid j)⟩ (by simpa using ne)
  · have := S.endBy i
    omega
  · have := S.endBy i
    omega
  · have := S.endBy i
    omega
  · simpa only [one_mul] using scale a (patch_pair d d' false false (.inl (by simpa using ne)))
  · have h : d.2 ≠ f'.val.1 := by intro e; have := congrArg Fin.val e; omega
    simpa only [one_mul] using scale a (patch_last d false f' h)
  · simpa only [one_mul] using scale a (patch_outer d false k' (by omega))
  · exact scale a (last_pair f f' (by simpa using ne))
  · exact scale a (last_outer f k')
  · exact scale a (outer_pair hu k k' (by simpa using ne))

theorem packed (hp : S.Packed y (4*(2*u^2)*a))
    (hx : ∀ b, y (P.parent b).val = (4*index b+1)*a)
    (hw : ∀ i (c : Cell u), Separate (y i) (S.height i) (patch c true * a) a) :
    (tape hu ha P).Packed (address u a y) (4*(2*u^2)*a) := by
  let T := tape hu ha P
  refine ⟨Nat.cast_nonneg _, fun _ => Nat.cast_nonneg _, ?_, ?_⟩
  · intro i
    rw [T.integral i, Rat.cast_natCast]
    exact_mod_cast top hu hp i
  · intro i j ne meet
    have mt : start P i < stop u S j ∧ start P j < stop u S i := by
      simpa only [Prefix.input, Instance.Meet, Nat.cast_lt, tape] using meet
    have sep : Separate (address u a y i) (T.height i) (address u a y j) (T.height j) := by
      rcases le_total (kind i) (kind j) with h | h
      · exact oriented hu P hp hx hw i j ne h mt
      · exact (oriented hu P hp hx hw j i ne.symm h mt.symm).symm
    rw [T.integral i, T.integral j, Rat.cast_natCast, Rat.cast_natCast]
    unfold Separate at sep
    exact_mod_cast sep

end Placement

/-- The initial parents use the middle halves of the tour blocks.
Later middle requests only have to fit in a middle half, with no
condition on which one they use. -/
theorem place (hp : S.Packed y (4*(2*u^2)*a))
    (hx : ∀ b, y (P.parent b).val = (4*index b+1)*a)
    (hi : ∀ i, ∃ b : Block u,
      (4*index b+1)*a ≤ y i ∧ y i + S.height i ≤ (4*index b+1)*a + 2*a) :
    ∃ z, (tape hu ha P).Packed z (4*(2*u^2)*a) := by
  refine ⟨_,Placement.packed hu ha P hp hx ?_⟩
  intro i c
  obtain ⟨b,lo,up⟩ := hi i
  have sep := Placement.scale a (Placement.parent_wall b c)
  rw [one_mul] at sep
  exact Or.imp (up.trans ·) (fun h => h.trans lo) sep

end DSA.Hardness.Grid
