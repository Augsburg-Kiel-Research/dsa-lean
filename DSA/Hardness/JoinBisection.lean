/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.JoinHalves
public import DSA.Hardness.TwoBisectData

@[expose] public section

/-!
## The initial state of the joining sequence

Split precisely the nonempty suffix classes. Unused labels contribute
nothing to the number of steps. A prefix request has one copy and
a test request has two. The resulting labels correspond bijectively
to those of the bisected instance, preserving all numerical data.
-/

namespace DSA.Hardness.Joining
open Join Join.Copies Finset

variable {J I : Type} [Fintype J] [Fintype I] (P : Prefix J) (S : Prefix I) (t : I → Fin 8)

/-- Never select an empty class for joining. -/
def halfInit : P.Arrival ⊕ Fin 8 → ℕ :=
  Sum.elim (fun _ => 0) (fun a => if a ∈ univ.image t then 1 else 0)

@[simp] theorem halfInit_front (j : J) : halfInit P t (P.spliceTag t (.inl j)) = 0 := rfl

@[simp] theorem halfInit_test (i : I) : halfInit P t (P.spliceTag t (.inr i)) = 1 :=
  ite_eq_left (mem_image_of_mem t (mem_univ i))

theorem splice_halves (large : ∀ j, 6 ≤ P.height j)
    (bounds : ∀ i, 3 ≤ S.height i ∧ S.height i ≤ 4) (hc : Queue.Compatible S.input t) :
    Halves (P.splice S).input (P.spliceTag t) (halfInit P t) := by
  have binary (a) : halfInit P t a ≤ 1 := by
    rcases a with a | a
    · exact Nat.zero_le _
    · change (if a ∈ univ.image t then 1 else 0) ≤ 1
      split <;> omega
  refine ⟨P.splice_queues S hc, ?_, ?_, binary, ?_, ?_⟩
  · rintro (j | i)
    · change (3 : ℚ) ≤ P.height j
      exact_mod_cast (show 3 ≤ P.height j by have := large j; omega)
    · change (3 : ℚ) ≤ S.height i
      exact_mod_cast (bounds i).1
  · rintro (j | i) h
    · simp at h
    · change (S.height i : ℚ) ≤ 4
      exact_mod_cast (bounds i).2
  · rintro (a | a) h
    · exact (Nat.not_lt_zero _ h).elim
    · change 0 < (if a ∈ univ.image t then 1 else 0) at h
      split at h
      · rename_i hmem
        obtain ⟨i,_,rfl⟩ := mem_image.mp hmem
        exact ⟨.inr i,rfl⟩
      · omega
  · rw [Fintype.sum_sum_type]
    have zero : ∑ a : P.Arrival, halfInit P t (.inl a) = 0 :=
      sum_eq_zero fun _ _ => rfl
    rw [zero,zero_add]
    simpa using sum_le_sum (s:=univ) (fun a _ => binary (.inr a))

theorem halfInit_two (i : I) : 2^halfInit P t (P.spliceTag t (.inr i)) = (2 : ℕ) := by
  rw [halfInit_test, pow_one]

/-- Relabel the one prefix copy by its original identifier, and the two
test copies by their original identifier together with their half index. -/
def halfEquiv : Copy (P.spliceTag t) (halfInit P t) ≃ J ⊕ (I × Fin 2) where
  toFun
    | ⟨.inl j,_⟩ => .inl j
    | ⟨.inr i,k⟩ => .inr (i, Fin.cast (halfInit_two P t i) k)
  invFun
    | .inl j => ⟨.inl j, ⟨0,by simp⟩⟩
    | .inr (i,k) => ⟨.inr i, Fin.cast (halfInit_two P t i).symm k⟩
  left_inv := by
    rintro ⟨(j | i), k⟩
    · apply congrArg (fun r => (⟨.inl j,r⟩ : Copy (P.spliceTag t) (halfInit P t)))
      have hk : k.val < 1 := k.isLt
      exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)).symm
    · exact congrArg (fun r => (⟨.inr i,r⟩ : Copy (P.spliceTag t) (halfInit P t)))
        (Fin.ext rfl)
  right_inv := by
    rintro (j | ⟨i,k⟩)
    · rfl
    · exact congrArg Sum.inr (Prod.ext rfl (Fin.ext rfl))

private theorem transport {A B : Type} [Fintype A] [Fintype B]
    {X : Instance A} {Y : Instance B} (f : A ≃ B)
    (start : ∀ i, Y.start (f i) = X.start i)
    (stop : ∀ i, Y.stop (f i) = X.stop i)
    (height : ∀ i, Y.height (f i) = X.height i) :
    opt X ≤ opt Y := by
  obtain ⟨y,h⟩ := opt_feasible Y
  apply opt_le
  refine ⟨fun i => y (f i), h.nonneg, fun i => h.bottom _, ?_, ?_⟩
  · intro i
    rw [← height]
    exact h.top _
  · intro i j ne meet
    rw [← height i, ← height j]
    apply h.sep _ _ (f.injective.ne ne)
    rwa [Instance.Meet, start, start, stop, stop]

theorem splice_opt :
    opt (refineBy (P.splice S).input (P.spliceTag t) (halfInit P t)) = opt (P.bisect S) := by
  let X := refineBy (P.splice S).input (P.spliceTag t) (halfInit P t)
  let Y := P.bisect S
  let f := halfEquiv P t
  have start (i) : Y.start (f i) = X.start i := by
    rcases i with ⟨(j | j),k⟩ <;> rfl
  have stop (i) : Y.stop (f i) = X.stop i := by
    rcases i with ⟨(j | j),k⟩ <;> rfl
  have height (i) : Y.height (f i) = X.height i := by
    rcases i with ⟨(j | i),k⟩
    · change (P.height j : ℚ) = (P.height j : ℚ) / 2^halfInit P t (P.spliceTag t (.inl j))
      rw [halfInit_front,pow_zero,div_one]
    · change (S.height i : ℚ)/2 = (S.height i : ℚ) / 2^halfInit P t (P.spliceTag t (.inr i))
      rw [halfInit_test,pow_one]
  apply le_antisymm (transport f start stop height)
  apply transport f.symm
  · intro j
    simpa using (start (f.symm j)).symm
  · intro j
    simpa using (stop (f.symm j)).symm
  · intro j
    simpa using (height (f.symm j)).symm

theorem splice_bisection (large : ∀ j, 6 ≤ P.height j)
    (bounds : ∀ i, 3 ≤ S.height i ∧ S.height i ≤ 4) (hc : Queue.Compatible S.input t) :
    ∃ init, Halves (P.splice S).input (P.spliceTag t) init ∧
      opt (refineBy (P.splice S).input (P.spliceTag t) init) ≤ opt (P.bisect S) :=
  ⟨halfInit P t, splice_halves P S t large bounds hc, (splice_opt P S t).le⟩

end DSA.Hardness.Joining
