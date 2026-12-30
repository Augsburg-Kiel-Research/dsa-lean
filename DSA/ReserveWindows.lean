/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveChanging

/-!
# A common exceptional set for all stopping rows in one copy

The set uses the changes of the expanded earlier envelopes in the
window of the given slot, across the entire strip. The stopping test
in one row pays for this common exceptional set.
-/

@[expose] public section

namespace DSA.Parameters.Trial

open Finset Reserve Time Reserve.Variation

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H) (y : ι → ℚ) (d : ℕ) (t : ℚ) (i : Fin D)

def fineLevel (i : Fin D) : Fin (D+2) := ⟨i.val+2,by omega⟩

noncomputable def increments {V : Node ι} (hv : V ∈ T.copies d) (hn : V.times.Nonempty) :=
  let axis := coord (marks T.envelopes (markSize D) V) ∘ Node.time hn
  let b := ((4*(base D)^8 : ℕ) : ℤ)
  (T.occupiedCopy y hv hn).moving (fineLevel i) axis
    (T.position d t - b) (T.position d t + b)

theorem increments_width {V : Node ι} (hv : V ∈ T.copies d) (hn : V.times.Nonempty) :
    Demand.width (T.mesh y).mass (T.increments y d t i hv hn) ≤
      T.nearChange y hv hn (T.position d t) :=
  (T.occupiedCopy y hv hn).weight_moving (fineLevel i) _ _ _
    (fun x => ((T.mesh y).mass_pos x).le)

theorem increments_whole {V : Node ι} (hv : V ∈ T.copies d) (hn : V.times.Nonempty) :
    ∀ x ∈ T.increments y d t i hv hn, ∀ w,
      (T.mesh y).index (i.val+2) x = (T.mesh y).index (i.val+2) w →
      w ∈ T.increments y d t i hv hn := by
  intro x hx w he
  apply (T.occupiedCopy y hv hn).moving_whole (fineLevel i) _ _ _ hx
  intro k
  apply Bool.eq_iff_iff.mpr
  rw [occupiedCopy_iff,occupiedCopy_iff]
  exact ⟨(T.region y d {Node.time hn k}).occupied_whole he.symm,
    (T.region y d {Node.time hn k}).occupied_whole he⟩

def quiet : Prop :=
  ∃ (hv : T.copyAt d t ∈ T.copies d) (hn : (T.copyAt d t).times.Nonempty),
    T.nearChange y hv hn (T.position d t) ≤ 1 / (base D : ℚ)^120

noncomputable def changes : Finset (T.Atom y) := by
  classical
  exact if h : T.quiet y d t then
    (T.mesh y).grow i (T.increments y d t i h.choose h.choose_spec.choose) else ∅

theorem changes_width :
    Demand.width (T.mesh y).mass (T.changes y d t i) ≤
      (1+32*(base D : ℚ)^56) * (1/(base D : ℚ)^120) := by
  unfold changes
  split
  · rename_i h
    exact ((T.mesh y).grow_width i _ (T.increments_whole y d t i _ _)).trans
      (mul_le_mul_of_nonneg_left ((T.increments_width y d t i _ _).trans
        h.choose_spec.choose_spec) (by positivity))
  · rw [Demand.width,sum_empty]
    positivity

variable {T y d t i} {x : T.Atom y} {r : RowId D}

theorem quiet_agreement (h : T.quiet y d t) (hx : x ∉ T.changes y d t i) (r : RowId D) :
    T.LocalAgreement y d (T.period d t r) t i x := by
  let V := T.copyAt d t
  have hv : V ∈ T.copies d := h.choose
  have hn : V.times.Nonempty := h.choose_spec.choose
  rw [changes,dite_eq_left h] at hx
  intro w hw s hs
  have hnot : w ∉ T.increments y d t i hv hn :=
    fun hw' => hx ((T.mesh y).grow_mem hw' hw)
  obtain ⟨h₁,h₂⟩ := mem_period.mp hs
  obtain ⟨k,hk,hks⟩ := Node.time_surj hn h₁
  obtain ⟨l,hl,hlt⟩ := Node.time_surj hn (T.in_copy d t)
  have he := (T.occupiedCopy y hv hn).stationary (fineLevel i)
    (coord (marks T.envelopes (markSize D) V) ∘ Node.time hn) _ _
    ((coord_mono _).comp (Node.time_mono hn)) hnot hk hl
  have eq : (T.occupiedCopy y hv hn).occupied (fineLevel i) w k =
      (T.occupiedCopy y hv hn).occupied (fineLevel i) w l := by
    apply he
    · rw [Function.comp_apply,hks,← axis_eq hv h₁]
      exact samePeriod_dist T.large h₂
    · rw [Function.comp_apply,hlt,← axis_eq hv (T.in_copy d t),mem_Icc]
      exact ⟨sub_le_self _ (by positivity),le_add_of_nonneg_right (by positivity)⟩
  have hm := Bool.eq_iff_iff.mp eq
  rw [occupiedCopy_iff,occupiedCopy_iff,hks,hlt] at hm
  exact hm

theorem no_first_cell {j : ℕ} {P : Finset ℚ}
    (h : (T.region y 0 P).occupied j x) : False := by
  obtain ⟨_,⟨_,_,q,_,h₁,_⟩,_⟩ := h
  exact Nat.not_lt_zero q.depth h₁

theorem schedule_agreement {z : Coins ι D} {P : Finset ℚ} {u : Fin (Draw.samples D)}
    (hs : T.schedule y z d t r = some (P,u)) (hx : x ∉ T.changes y d t i) :
    T.LocalAgreement y d P t i x := by
  by_cases hd : d = 0
  · subst d
    exact fun _ _ _ _ => iff_of_false no_first_cell no_first_cell
  unfold schedule decision at hs
  split_ifs at hs
  rename_i hcopy hstop
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj hs)
  apply quiet_agreement _ hx
  have hv : T.copyAt d t ∈ T.copies d := by
    rw [copyAt,dite_eq_left hcopy]
    exact hcopy.choose_spec.1
  have hn : (T.copyAt d t).times.Nonempty := ⟨t,T.in_copy d t⟩
  refine ⟨hv,hn,le_of_not_gt fun h => (hstop.resolve_left hd) ?_⟩
  exact ⟨hv,hn,t,mem_period.mpr ⟨T.in_copy d t,fun _ => Iff.rfl⟩,h⟩

end DSA.Parameters.Trial
