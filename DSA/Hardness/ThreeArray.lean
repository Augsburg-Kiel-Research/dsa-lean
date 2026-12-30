/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ThreeArrayPeak
public import DSA.Hardness.ThreeArrayPlace

@[expose] public section

/-!
## A packing at the peak of the three-height array

The tour determines all addresses except for the tests. Each test
room occupies the middle 22 cells of its initial block. The two
end walls of each block remain at their addresses until their own
column is replaced.
-/

namespace DSA.Hardness.Three.Array
open Spacing

variable {u m : ℕ} {I : Type}

namespace Placement

variable {S : Prefix I} (L : S.Layout m 22)

def address (u : ℕ) : Job u I → ℕ
  | .inl b => first b
  | .inr (.inl c) => patch c 0
  | .inr (.inr (.inl x)) => patch x.1 (piece x.2)
  | .inr (.inr (.inr (.inl i))) => room L i
  | .inr (.inr (.inr (.inr (.inl x)))) => patch x.1 (piece x.2)
  | .inr (.inr (.inr (.inr (.inr (.inl b))))) => last b
  | .inr (.inr (.inr (.inr (.inr (.inr x))))) => outer u x

theorem top (hu : 0 < u) (hm : m = 2*u^2) (i : Job u I) :
    address L u i + height u S i ≤ 32*m := by
  subst m
  rcases i with b | c | x | i | y | f | z
  · exact first_top b
  · exact patch_top c 0
  · simp only [address, height, piece_size]
    exact patch_top x.1 _
  · exact room_top L i
  · simp only [address, height, piece_size]
    exact patch_top y.1 _
  · exact (last_top f).trans (Nat.sub_le _ _)
  · exact outer_top hu z

private def kind : Job u I → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr (.inl _))) => 3
  | .inr (.inr (.inr (.inr (.inl _)))) => 4
  | .inr (.inr (.inr (.inr (.inr (.inl _))))) => 5
  | .inr (.inr (.inr (.inr (.inr (.inr _))))) => 6

private theorem diff (x y : Cell u × Bool) (ne : x ≠ y) :
    x.1 ≠ y.1 ∨ piece x.2 ≠ piece y.2 := by
  by_contra! h
  exact ne (Prod.ext h.1 (piece_inj h.2))

/-- The order on kinds is used only to handle each pair once. An
initial block can coexist only with patches in different rows, and
a final block only with patches in different columns. -/
private theorem oriented (hu : 0 < u) (i j : Job u I) (ne : i ≠ j) (ord : kind i ≤ kind j)
    (meet : start u S i < stop u S j ∧ start u S j < stop u S i) :
    Separate (address L u i) (height u S i) (address L u j) (height u S j) := by
  have before : beginTests u = 2*u+1 := rfl
  have after : afterTests u S = beginTests u + (S.T+1) := rfl
  rcases i with b | c | x | i | y | f | z <;> rcases j with b' | c' | x' | j | y' | f' | z'
  all_goals simp only [kind] at ord
  all_goals try (exfalso; revert ord; decide)
  all_goals simp only [start, stop] at meet
  all_goals simp only [address, height, piece_size]
  · exact first_pair b b' (by simpa using ne)
  · exact first_patch b c' 0 (by intro e; have := congrArg Fin.val e; omega)
  · exact first_patch b x'.1 (piece x'.2) (by intro e; have := congrArg Fin.val e; omega)
  · omega
  · omega
  · omega
  · omega
  · exact patch_pair c c' 0 0 (.inl (by simpa using ne))
  · exact patch_pair c x'.1 0 (piece x'.2) (.inr (piece_ne _))
  · exact (room_wall L j c).symm
  · exact patch_pair c y'.1 0 (piece y'.2) (.inr (piece_ne _))
  · exact patch_last c 0 f' (by intro e; have := congrArg Fin.val e; omega)
  · exact patch_outer c 0 z' (by omega)
  · exact patch_pair x.1 x'.1 _ _ (diff x x' (by simpa using ne))
  · omega
  · omega
  · omega
  · omega
  · apply room_pair L i j (by simpa using ne)
    simp only [Prefix.input, Instance.Meet, Nat.cast_lt]
    omega
  · have := S.endBy i
    omega
  · have := S.endBy i
    omega
  · have := S.endBy i
    omega
  · exact patch_pair y.1 y'.1 _ _ (diff y y' (by simpa using ne))
  · exact patch_last y.1 (piece y.2) f' (by intro e; have := congrArg Fin.val e; omega)
  · exact patch_outer y.1 (piece y.2) z' (by omega)
  · exact last_pair f f' (by simpa using ne)
  · exact last_outer f z'
  · exact outer_pair hu z z' (by simpa using ne)

theorem packed (hu : 0 < u) (hm : m = 2*u^2) :
    (tape u hu S).Packed (address L u) (32*m) := by
  let T := tape u hu S
  refine ⟨Nat.cast_nonneg _, fun _ => Nat.cast_nonneg _, ?_, ?_⟩
  · intro i
    rw [T.integral i, Rat.cast_natCast]
    exact_mod_cast top L hu hm i
  · intro i j ne meet
    have mt : start u S i < stop u S j ∧ start u S j < stop u S i := by
      simpa only [Prefix.input, Instance.Meet, Nat.cast_lt, tape] using meet
    have sep : Separate (address L u i) (T.height i) (address L u j) (T.height j) := by
      rcases le_total (kind i) (kind j) with h | h
      · exact oriented L hu i j ne h mt
      · exact (oriented L hu j i ne.symm h mt.symm).symm
    rw [T.integral i, T.integral j, Rat.cast_natCast, Rat.cast_natCast]
    unfold Separate at sep
    exact_mod_cast sep

end Placement

/-- An intended layout of the tests gives a packing of the entire array. -/
theorem place (S : Prefix I) (hu : 0 < u) (hm : m = 2*u^2) (L : S.Layout m 22) :
    ∃ y, (tape u hu S).Packed y (32*m) :=
  ⟨_, Placement.packed L hu hm⟩

end DSA.Hardness.Three.Array
