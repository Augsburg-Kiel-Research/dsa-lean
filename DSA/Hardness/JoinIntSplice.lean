/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.JoinInt
public import DSA.Hardness.TwoQueuePrefix
public import DSA.Hardness.SplitTestParts

@[expose] public section

/-!
# Restoring the suffix in integral steps

The prefix stays unchanged. Within each nonempty suffix queue the
common height determines the number of additions. Eight arbitrary
queues need at most 24 steps. With four labels for each height the
sharper bound is 20.
-/

namespace DSA.Hardness.Joining
open Join Finset
open scoped Classical

variable {J I : Type} [Fintype J] [Fintype I] (P : Prefix J) (S : Prefix I) (t : I → Fin 8)

noncomputable def unitInit : P.Arrival ⊕ Fin 8 → ℕ :=
  Sum.elim (fun _ => 0) (fun a =>
    if h : ∃ i, t i = a then S.height h.choose - 1 else 0)

@[simp] theorem unitInit_front (j : J) : unitInit P S t (P.spliceTag t (.inl j)) = 0 := rfl

theorem unitInit_test (hc : Queue.Compatible S.input t) (i : I) :
    unitInit P S t (P.spliceTag t (.inr i)) + 1 = S.height i := by
  have h : ∃ j, t j = t i := ⟨i,rfl⟩
  have he := (hc h.choose i h.choose_spec).1
  rw [S.integral,S.integral,Nat.cast_inj] at he
  simp only [unitInit,Prefix.spliceTag,Sum.map_inr,Sum.elim_inr,dite_eq_left h,he,
    Nat.sub_add_cancel (S.pos i)]

private theorem units_bounded (b : Fin 8 → ℕ) (bound : ∀ i, S.height i ≤ b (t i) + 1) :
    ∑ a, unitInit P S t a ≤ ∑ a, b a := by
  rw [Fintype.sum_sum_type]
  have zero : ∑ a : P.Arrival, unitInit P S t (.inl a) = 0 := sum_eq_zero fun _ _ => rfl
  rw [zero,zero_add]
  refine sum_le_sum fun a _ => ?_
  simp only [unitInit,Sum.elim_inr]
  split
  · rename_i h
    have := bound h.choose
    rw [h.choose_spec] at this
    omega
  · exact Nat.zero_le _

theorem units_24 (bound : ∀ i, S.height i ≤ 4) :
    ∑ a, unitInit P S t a ≤ 24 := by
  simpa using units_bounded P S t (fun _ => 3) bound

theorem units_20 (bound : ∀ i, S.height i = 3 + (t i).val / 4) :
    ∑ a, unitInit P S t a ≤ 20 := by
  refine (units_bounded P S t (fun a => 2 + a.val/4) ?_).trans_eq ?_
  · intro i
    rw [bound]
    omega
  · decide

theorem unitPlan (hc : Queue.Compatible S.input t) (bound : ∀ i, S.height i ≤ 4) :
    Units.Plan (P.splice S).input (P.splice S).height (P.spliceTag t) (unitInit P S t) 4 := by
  refine ⟨(P.splice S).integral, P.splice_queues S hc, ?_, ?_, ?_⟩
  · rintro (j | i) h
    · simp at h
    · exact (unitInit_test P S t hc i).symm
  · rintro (a | a)
    · exact show 0 < 4 by decide
    · simp only [unitInit, Sum.elim_inr]
      split
      · rename_i h
        have := bound h.choose
        omega
      · decide
  · rintro (a | a) h
    · exact (Nat.not_lt_zero _ h).elim
    · simp only [unitInit, Sum.elim_inr] at h
      split at h
      · rename_i e
        exact ⟨.inr e.choose,congrArg Sum.inr e.choose_spec⟩
      · omega

private theorem pieces (hc : Queue.Compatible S.input t) (bound : ∀ i, S.height i ≤ 4)
    (i : I) :
    unitInit P S t (P.spliceTag t (.inr i)) + 1 = S.copies 4 i := by
  rw [unitInit_test P S t hc,Prefix.copies,ite_eq_left (bound i)]

private noncomputable def unitEquiv (hc : Queue.Compatible S.input t)
    (bound : ∀ i, S.height i ≤ 4) :
    Units.Item (P.spliceTag t) (unitInit P S t) ≃ J ⊕ S.Parts 4 where
  toFun
    | ⟨.inl j,_⟩ => .inl j
    | ⟨.inr i,k⟩ => .inr ⟨i,Fin.cast (pieces P S t hc bound i) k⟩
  invFun
    | .inl j => ⟨.inl j, ⟨0,Nat.succ_pos _⟩⟩
    | .inr ⟨i,k⟩ => ⟨.inr i,Fin.cast (pieces P S t hc bound i).symm k⟩
  left_inv := by
    rintro ⟨(j | i), k⟩
    · have eq : k = ⟨0,Nat.succ_pos _⟩ := Subsingleton.elim (α := Fin 1) _ _
      subst k
      rfl
    · rfl
  right_inv := by
    rintro (j | ⟨i,k⟩)
    · rfl
    · exact congrArg Sum.inr (congrArg (Sigma.mk i) (Fin.ext rfl))

theorem split_units_opt (hc : Queue.Compatible S.input t) (bound : ∀ i, S.height i ≤ 4) :
    opt ((unitPlan P S t hc bound).atState
      (show unitInit P S t ≤ unitInit P S t from le_rfl)) ≤
      opt (P.splice (S.splitAt 4)).input := by
  let X := (unitPlan P S t hc bound).atState (show unitInit P S t ≤ unitInit P S t from le_rfl)
  let Y := (P.splice (S.splitAt 4)).input
  let f := unitEquiv P S t hc bound
  have start (i) : Y.start (f i) = X.start i := by
    rcases i with ⟨(j | j),k⟩ <;> rfl
  have stop (i) : Y.stop (f i) = X.stop i := by
    rcases i with ⟨(j | j),k⟩ <;> rfl
  have height (i) : Y.height (f i) = X.height i := by
    rcases i with ⟨(j | i),k⟩
    · have h : k.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k.isLt)
      change (P.height j : ℚ) = (Units.size (P.splice S).height (P.spliceTag t)
        (unitInit P S t) ⟨.inl j,k⟩ : ℚ)
      simp only [Units.size,h,ite_true,unitInit_front,Nat.sub_zero]
      rfl
    · change (S.partHeight 4 i : ℚ) = (Units.size (P.splice S).height (P.spliceTag t)
        (unitInit P S t) ⟨.inr i,k⟩ : ℚ)
      simp only [Prefix.partHeight,ite_eq_left (bound i),Units.size,Nat.cast_inj]
      have := unitInit_test P S t hc i
      change 1 = if k.val = 0 then S.height i - unitInit P S t (P.spliceTag t (.inr i)) else 1
      split <;> omega
  obtain ⟨y,hy⟩ := opt_feasible Y
  apply opt_le
  refine ⟨fun i => y (f i),hy.nonneg,fun i => hy.bottom _,?_,?_⟩
  · intro i
    change y (f i) + X.height i ≤ _
    rw [← height]
    exact hy.top _
  · intro i j ne meet
    change y (f i) + X.height i ≤ y (f j) ∨ y (f j) + X.height j ≤ y (f i)
    rw [← height i,← height j]
    apply hy.sep _ _ (f.injective.ne ne)
    rwa [Instance.Meet,start,start,stop,stop]

variable {L K count : ℕ}

theorem integer_join_of_count (hc : Queue.Compatible S.input t) (bound : ∀ i, S.height i ≤ 4)
    (hK : 0 < K) (hL : 0 < L) (hp : (P.splice S).input.peak = K)
    (num : 0 < count) (lim : ∑ a, unitInit P S t a ≤ count)
    (fit : opt (P.splice (S.splitAt 4)).input ≤ K)
    (loss : (1+1/(14280*(L : ℝ)))*K ≤ opt (P.splice S).input) :
    ∃ r, 2 ≤ r ∧ r ≤ 4 ∧ UnitGain r K ((K : ℝ)/(count*14280*L)) :=
  unit_average (unitPlan P S t hc bound) hp hK hL num lim
    ((split_units_opt P S t hc bound).trans fit) loss

/-- No balance assumption on the eight queue labels is needed. -/
theorem integer_join (hc : Queue.Compatible S.input t) (bound : ∀ i, S.height i ≤ 4)
    (hK : 0 < K) (hL : 0 < L) (hp : (P.splice S).input.peak = K)
    (fit : opt (P.splice (S.splitAt 4)).input ≤ K)
    (loss : (1+1/(14280*(L : ℝ)))*K ≤ opt (P.splice S).input) :
    ∃ r, 2 ≤ r ∧ r ≤ 4 ∧ UnitGain r K ((K : ℝ)/(24*14280*L)) := by
  simpa only [Nat.cast_ofNat] using integer_join_of_count P S t hc bound hK hL hp
    (by decide : 0 < 24) (units_24 P S t bound) fit loss

end DSA.Hardness.Joining
