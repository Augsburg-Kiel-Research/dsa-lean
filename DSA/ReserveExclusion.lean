/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveWindows
public import DSA.DrawState

/-!
# Width outside useful gaps on the actual trial paths

An excluded atom was marked at an earlier stop. Compare that stop to
the current gap at the same slot. A useful point in the gap rules out
selection at the earlier stop. Outside the changing cells and parent
boundaries the atom is therefore at an end of an earlier long gap.
-/

@[expose] public section

namespace DSA.Parameters.Trial

open Finset Reserve Time

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H) (y : ι → ℚ) (z : Coins ι D) (t : ℚ)

theorem threshold_raised (d : ℕ) (x : T.Atom y) (i : Fin D) :
    i.val < ((T.gridState y z t d).value x).threshold ↔
      ∃ k < d, ∃ P u, T.schedule y z k t ((T.mesh y).rowId x) = some (P,u) ∧
        (T.selection y k P).marked i x := by
  induction d with
  | zero =>
    change i.val < 0 ↔ _
    simp
  | succ d ih =>
    rw [gridState_act]
    have eq : i.val < (((T.gridState y z t d).value x).act
          (T.action y d (T.schedule y z d t) x)).threshold ↔
        i.val < ((T.gridState y z t d).value x).threshold ∨
          ∃ P u, T.schedule y z d t ((T.mesh y).rowId x) = some (P,u) ∧
            (T.selection y d P).marked i x := by
      unfold action
      cases T.schedule y z d t ((T.mesh y).rowId x) with
      | none => simp [Status.act]
      | some p =>
        obtain ⟨P,u⟩ := p
        simp [Status.act,Status.threshold_renew,lt_max_iff,Mask.high_iff,Selection.covered]
    rw [eq,ih]
    constructor
    · rintro (⟨k,hk,h⟩ | h)
      · exact ⟨k,Nat.lt_succ_of_lt hk,h⟩
      · exact ⟨d,Nat.lt_succ_self _,h⟩
    · rintro ⟨k,hk,h⟩
      rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | hl
      · exact Or.inr h
      · exact Or.inl ⟨k,hl,h⟩

noncomputable def exceptional (d : ℕ) (i : Fin D) :=
  T.changes y d t i ∪ (T.mesh y).boundaries i ∪ T.longEnds y d t i

theorem exceptional_width (d : ℕ) (i : Fin D) :
    Demand.width (T.mesh y).mass (T.exceptional y t d i) ≤
      (1+32*(base D : ℚ)^56) * (1/(base D : ℚ)^120) + 8/(base D : ℚ)^42 +
        1/(base D : ℚ)^7 := by
  have hw (x) := ((T.mesh y).mass_pos x).le
  exact (Demand.union_bound hw _ _).trans (add_le_add
    ((Demand.union_bound hw _ _).trans (add_le_add (T.changes_width y d t i)
      ((T.mesh y).boundaries_width i))) (T.ends_width y d t i))

noncomputable def exceptions :=
  (range (stages D)).biUnion fun d => univ.biUnion (T.exceptional y t d)

theorem exceptions_width :
    Demand.width (T.mesh y).mass (T.exceptions y t) ≤ Scales.error (base D) := by
  have hw (x) := ((T.mesh y).mass_pos x).le
  have hb := base_large T.large
  have hd := T.large
  have hp : stages D ≤ base D := (Nat.le_self_pow (by decide : 6 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 10^6))
  apply (Demand.width_union hw _ _).trans
  apply (sum_le_sum (s := range (stages D)) fun d _ =>
    (Demand.width_union hw _ (T.exceptional y t d)).trans
      (sum_le_sum (s := univ) (fun i _ => T.exceptional_width y t d i))).trans
  rw [sum_const,sum_const,card_univ,Fintype.card_fin,card_range,nsmul_eq_mul,nsmul_eq_mul,
    ← mul_assoc]
  exact omitted_arithmetic (by exact_mod_cast (show 8 ≤ base D by omega)) (by positivity)
    (by exact_mod_cast hp) (by positivity) (by exact_mod_cast (show D ≤ base D by omega))

theorem excluded_subset {d : ℕ} (hd : d ≤ stages D) :
    T.excluded y (T.frame y z d t) (T.gridState y z t d) ⊆ T.exceptions y t := by
  classical
  intro x hx
  obtain ⟨_,u,i,g,hu,hx,ht⟩ := mem_filter.mp hx
  obtain ⟨k,hk,P,v,hs,hm⟩ := (T.threshold_raised y z t d x i).mp ht
  have hp : t ∈ P := (T.frame y z k t).covers _ (T.in_copy _ _) _ _ _ hs
  obtain ⟨Q,w,b,hb,hstop,hc,he,hle,_⟩ := hu
  have hq : t ∈ Q := (T.frame y z d t).covers _ (T.in_copy _ _) _ _ _ hstop
  have hkeep : ¬ (T.selection y k P).marked i b := by
    intro hmark
    have hs' : T.schedule y z k t ((T.mesh y).rowId b) = some (P,v) := by
      rw [chosen_row hc hb hx,hs]
    have h := (T.threshold_raised y z t d b i).mpr ⟨k,hk,P,v,hs',hmark⟩
    rw [he] at h
    exact h.not_ge hle
  refine mem_biUnion.mpr ⟨k,mem_range.mpr (hk.trans_le hd),
    mem_biUnion.mpr ⟨i,mem_univ _,?_⟩⟩
  by_cases hv : x ∈ T.changes y k t i
  · exact mem_union_left _ (mem_union_left _ hv)
  by_cases hi : x ∈ (T.mesh y).boundaries i
  · exact mem_union_left _ (mem_union_right _ hi)
  exact mem_union_right _ ((schedule_agreement hs hv).end_of_gap hp hi hc hq hk.le hx hm
    ⟨b,hb,hkeep⟩)

/-- The excluded width test is deterministic. It holds for every family
of draws and every depth of the time tree. -/
theorem exclusion {d : ℕ} (hd : d ≤ stages D) :
    T.SmallExclusion y (T.frame y z d t) (T.gridState y z t d) :=
  (Demand.width_mono (fun x => ((T.mesh y).mass_pos x).le)
    (T.excluded_subset y z t hd)).trans (T.exceptions_width y t)

end DSA.Parameters.Trial
