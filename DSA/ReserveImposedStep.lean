/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveExclusion
public import DSA.Comparison

/-!
# The step which imposed a band

For a surviving request, a frozen atom at its rank identifies a step
where that atom first froze. All possible gap transfers were tested
prior to the home decision, including at the identified step.
-/

@[expose] public section

namespace DSA.Parameters.Trial

open Finset Reserve Time

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H) (y : ι → ℚ) (z : Coins ι D) (t : ℚ)

def ImposedAt (q : Ranked ι) (i : Fin D) : Prop :=
  Scales.β (base D)*Scales.w (base D) (i.val+1) < T.rounded.height q.label ∧
  T.rounded.height q.label < Scales.band (base D) (i.val+1) ∧
  ∃ x ∈ T.strip y q.label, ((T.gridState y z t (q.depth+1)).value x).index = i ∧
    ((T.gridState y z t (q.depth+1)).value x).frozen

def Imposed (q : Ranked ι) : Prop := ∃ i, T.ImposedAt y z t q i

variable {T y z t} {q : Ranked ι} {d : ℕ} {i : Fin D} {x : T.Atom y}

theorem first_freeze (hi : ((T.gridState y z t d).value x).index = i)
    (hf : ((T.gridState y z t d).value x).frozen) :
    ∃ k < d, ∃ P u, T.schedule y z k t ((T.mesh y).rowId x) = some (P,u) ∧
      (T.selection y k P).marked i x ∧ ((T.gridState y z t k).value x).threshold ≤ i.val ∧
      ((T.gridState y z t k).value x).index = i := by
  induction d with
  | zero => exact (Nat.not_lt_zero _ hf).elim
  | succ d ih =>
    rw [gridState_act] at hi hf
    have old := (Status.same_index hf).symm.trans hi
    by_cases h : ((T.gridState y z t d).value x).frozen
    · obtain ⟨k,hk,h⟩ := ih old h
      exact ⟨k,Nat.lt_succ_of_lt hk,h⟩
    have hh := (Status.test _ _).mp hf
    have h₁ : ((T.gridState y z t d).value x).threshold ≤ i.val :=
      le_of_not_gt (fun h' => h (by rw [Status.frozen,old]; exact h'))
    rw [old,action] at hh
    cases he : T.schedule y z d t ((T.mesh y).rowId x) with
    | none =>
      rw [he,Status.act] at hh
      exact (hh.not_ge h₁).elim
    | some p =>
      obtain ⟨P,u⟩ := p
      simp only [he,Status.act,Status.threshold_renew,lt_max_iff,Mask.high_iff,
        Selection.covered] at hh
      exact ⟨d,Nat.lt_succ_self _,P,u,he,hh.resolve_left (not_lt.mpr h₁),h₁,old⟩

theorem survives_suffix (a : T.State y) (keep : Ranked ι → Bool) (fs gs : List (Frame D))
    (h : T.survivors y a keep (fs ++ gs) q) :
    ∃ keep', T.survivors y (T.lastState y a fs) keep' gs q := by
  induction fs generalizing a keep with
  | nil => exact ⟨keep,h⟩
  | cons f fs ih =>
    rw [List.cons_append,survivors] at h
    exact ih _ _ h

theorem remaining_active {h : T.Witness y} (hq : q ∈ h.remaining z t) :
    q ∈ T.rankedAt T.root t := (mem_staying.mp (mem_filter.mp hq).1).1

theorem remaining_misses {h : T.Witness y} (hq : q ∈ h.remaining z t) (hd : d ≤ q.depth) :
    T.claim y d (T.schedule y z d t) (T.gridState y z t d) q = none := by
  obtain ⟨_,he,_⟩ := split_route T y z t (hd.trans_lt (ranked_valid (remaining_active hq)).1.1)
  have hs := h.home_survives z (mem_filter.mp hq).1 (mem_filter.mp hq).2
  rw [he] at hs
  obtain ⟨_,hr⟩ := survives_suffix _ _ _ _ hs
  rw [survivors] at hr
  exact (mem_remain.mp (survivors_subset hr)).2 hd

theorem remaining_not_used {h : T.Witness y} (hq : q ∈ h.remaining z t)
    (hd : d ≤ q.depth) {g : Finset (T.Atom y)} {P : Finset ℚ} {u : Fin (Draw.samples D)}
    (hs : T.schedule y z d t ((T.mesh y).rowId x) = some (P,u))
    (hc : T.chosen y d P i g) (hx : x ∈ g) (he : x ∈ T.strip y q.label)
    (hl : ((T.gridState y z t d).value x).threshold ≤ i.val)
    (hi : ((T.gridState y z t d).value x).index = i) : False := by
  let v : Fin D := ⟨_,hl.trans_lt i.isLt⟩
  exact missed (remaining_misses hq hd) (v,i,g) ⟨⟨P,u,x,hx,hs,hc,rfl,hl,hi⟩,x,he,hx⟩

end DSA.Parameters.Trial
