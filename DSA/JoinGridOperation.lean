/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinPersistent
public import DSA.JoinPowerLaw

@[expose] public section

namespace DSA.Join.Grid
open Finset
open scoped Classical
variable {a b q : ℕ} {c m δ : ℝ}


def marked : Job a b → Prop := Sum.elim (fun _ => False) (Sum.elim (fun _ => True) (fun _ => False))

theorem ordered (i j : Job a b) (hi : marked i) (hj : marked j)
    (h : (joined a b).start i < (joined a b).start j) :
    (joined a b).stop i ≤ (joined a b).stop j := by
  rcases i with c|r|u <;> rcases j with d|s|v <;> simp [marked,joined,first] at hi hj h

theorem fiber_pair (i : Pair a b) :
    fiber (@joinTag (Cell a b) (Pair a b) (Triple a b)) (.inr (.inl i)) =
      {Sum.inr (.inl (i,0)),Sum.inr (.inl (i,1))} := by
  ext (j|⟨j,e⟩|j) <;> simp [joinTag]
  have hv : e = 0 ∨ e = 1 := by omega
  tauto

theorem others (i : Job a b) (hi : ¬marked i) : (fiber joinTag i).card = 1 := by
  rcases i with c|r|u
  · have he : fiber (@joinTag (Cell a b) (Pair a b) (Triple a b)) (.inl c) = {.inl c} := by
      ext (j|j|j) <;> simp [joinTag]
    rw [he,card_singleton]
  · exact (hi trivial).elim
  · have he : fiber (@joinTag (Cell a b) (Pair a b) (Triple a b)) (.inr (.inr u)) =
        {Sum.inr (.inr u)} := by ext (j|j|j) <;> simp [joinTag]
    rw [he,card_singleton]

theorem pairOperation (a b : ℕ) :
    BatchPair.Pairs (original a b) (joined a b) joinTag marked 1 := by
  refine ⟨formed ..,le_rfl,?_,?_,?_,ordered⟩
  · rintro (i|i|i) <;> norm_num [original,cut,joined,width]
  · rintro (i|i|i) h <;> simp [joinTag,marked,original,cut] at h ⊢
  · intro j
    by_cases hj : marked j
    · rw [ite_eq_left hj]
      rcases j with c|r|u
      · exact False.elim hj
      · rw [fiber_pair,card_insert_of_notMem (by simp),card_singleton]
      · exact False.elim hj
    rw [ite_eq_right hj,others j hj]

theorem unitOperation (ha : 0 < a) (hb : 2 ≤ b) :
    Units.Operation (original a b) (joined a b) joinTag marked 2 := by
  refine ⟨⟨Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (fun _ => 3)),?_⟩,formed ..,le_rfl,
    ⟨.inr (.inl (⟨0,ha⟩,⟨0,by omega⟩)),trivial⟩,ordered,?_,others⟩
  · rintro (i|i|i) <;> norm_num [original,cut,joined,width]
  · rintro (i|i|i) hi
    · exact False.elim hi
    · exact ⟨.inr (.inl (i,0)),.inr (.inl (i,1)),by simp,by rw [fiber_pair];ext;simp,rfl,by norm_num [original,cut],by simpa using pairs i⟩
    · exact False.elim hi

end DSA.Join.Grid
