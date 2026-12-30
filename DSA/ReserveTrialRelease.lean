/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveRowsState

/-!
# Physical deposits and transfer choices

A candidate transfer tests the whole used gap. Only its useful atoms
enter the deposit. A request still at home misses every deposit, either
by the gap test or because it was active in defining the earlier masks.
-/

@[expose] public section

namespace DSA.Reserve

theorem successor_injective {D : ℕ} : Function.Injective (successor (D := D)) := by
  intro i j h
  have eq (k : Fin D) : Option.elim (successor k) D Fin.val = k.val + 1 := by
    unfold successor
    split
    · rfl
    · change D = k.val + 1
      omega
  apply Fin.ext
  exact Nat.succ.inj ((eq i).symm.trans ((congrArg (fun k => Option.elim k D Fin.val) h).trans (eq j)))

noncomputable def pick {B : Type*} (p : B → Prop) : Option B := by
  classical
  exact if h : ∃ b, p b then some h.choose else none

theorem picked {B : Type*} {p : B → Prop} {b : B} (h : pick p = some b) : p b := by
  unfold pick at h
  split at h
  · rename_i he
    cases h
    exact he.choose_spec
  · contradiction

theorem missed {B : Type*} {p : B → Prop} (h : pick p = none) (b : B) : ¬ p b := by
  unfold pick at h
  split at h
  · contradiction
  · exact fun hb => (by assumption : ¬ ∃ x, p x) ⟨b,hb⟩

end DSA.Reserve

namespace DSA.Parameters.Trial

open Finset Reserve Time

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H) (y : ι → ℚ) (d : ℕ) (σ : Stops D) (a : T.State y)

abbrev Hole := Fin D × Finset (T.Atom y)
abbrev GapKey := Fin D × T.Hole y

def candidate (q : Ranked ι) (b : T.GapKey y) : Prop :=
  T.used y d σ a b.1 b.2.1 b.2.2 ∧ ∃ x ∈ T.strip y q.label, x ∈ b.2.2

noncomputable def claim (q : Ranked ι) := pick (T.candidate y d σ a q)

def released (x : T.Atom y) : Prop :=
  ∃ u i g, T.used y d σ a u i g ∧ x ∈ T.useful y a i g

noncomputable def deposit (x : T.Atom y) : Option (Address.Cell D) := by
  classical
  exact if T.released y d σ a x then some ((T.mesh y).destination x (a.value x).index)
    else none

variable {T y d σ a} {u i : Fin D} {g : Finset (T.Atom y)}
    {t : ℚ} {q : Ranked ι} {x : T.Atom y} {c : Address.Cell D}

theorem used_covered (h : T.used y d σ a u i g) (ht : σ.covers t) :
    ∃ P, T.chosen y d P i g ∧ t ∈ P := by
  obtain ⟨P,z,w,_,hs,hc,_⟩ := h
  exact ⟨P,hc,ht _ _ _ hs⟩

theorem Witness.claim_size (h : T.Witness y) (ht : σ.covers t)
    (hq : q ∈ T.rankedAt T.root t) (hd : d ≤ q.depth) {b : T.Hole y}
    (hc : T.claim y d σ a q = some (u,b)) :
    T.rounded.height q.label ≤ Scales.β (base D) * Scales.w (base D) u.val := by
  obtain ⟨hu,hx⟩ := picked hc
  obtain ⟨P,hp,ht⟩ := used_covered hu ht
  obtain ⟨_,_,_,_,_,_,_,hle,_⟩ := hu
  exact h.transfer_size hp ht hq hd hx hle

theorem deposited (h : T.deposit y d σ a x = some c) :
    T.released y d σ a x ∧ c = (T.mesh y).destination x (a.value x).index := by
  unfold deposit at h
  split at h
  · exact ⟨by assumption,(Option.some.inj h).symm⟩
  · contradiction

theorem useful_deposit (h : T.used y d σ a u i g) (hx : x ∈ T.useful y a i g) :
    T.deposit y d σ a x = some ((T.mesh y).destination x i) := by
  have hr : T.released y d σ a x := ⟨u,i,g,h,hx⟩
  rw [deposit,ite_eq_left hr,(used_status h hx).2.1]

theorem deposit_location (h : T.deposit y d σ a x = some c) :
    c.1.val = (a.value x).index.val + 1 ∧ x ∈ (T.mesh y).fiber c.1.val c.2.val :=
  (T.mesh y).destination_iff.mp (deposited h).2.symm

theorem deposit_freezes (h : T.deposit y d σ a x = some c) :
    ¬ (a.value x).frozen ∧ ((T.advance y d σ a).value x).frozen ∧
      ((T.advance y d σ a).value x).index = (a.value x).index := by
  obtain ⟨u,i,g,hu,hx⟩ := (deposited h).1
  obtain ⟨_,hi,_,hf⟩ := used_status hu hx
  rw [hf,Status.frozen,hi]
  exact ⟨not_lt.mpr (mem_filter.mp hx).2,Nat.lt_succ_self _,rfl⟩

theorem Witness.free_deposit (h : T.Witness y) (ht : σ.covers t)
    (hx : T.deposit y d σ a x = some c) : T.FreePoint y t c := by
  obtain ⟨⟨u,i,g,hu,hux⟩,rfl⟩ := deposited hx
  obtain ⟨P,hc,ht'⟩ := used_covered hu ht
  exact h.gap_free hc ht' (mem_filter.mp hux).1 _

theorem avoids_deposit (ht : σ.covers t) (hx : T.deposit y d σ a x = some c)
    (hq : q ∈ T.rankedAt T.root t) (hn : d ≤ q.depth → T.claim y d σ a q = none) :
    x ∉ T.strip y q.label := by
  obtain ⟨u,i,g,hu,hx⟩ := (deposited hx).1
  have hg := (mem_filter.mp hx).1
  intro he
  rcases le_or_gt d q.depth with hd | hd
  · exact missed (hn hd) (u,i,g) ⟨hu,x,he,hg⟩
  · obtain ⟨P,hc,ht'⟩ := used_covered hu ht
    exact no_previous hc ht' hg ⟨q,hq,hd,he⟩

/-- Two used gaps of the same destination label cannot overlap in a
child, even when the period and stops differ between rows. -/
theorem used_disjoint {i' u' : Fin D} {g' : Finset (T.Atom y)}
    (h : T.used y d σ a u i g) (h' : T.used y d σ a u' i' g')
    (he : successor i = successor i') (hx : x ∈ g) (hx' : x ∈ g') : g = g' := by
  obtain rfl := successor_injective he
  obtain ⟨P,z,hs,hc⟩ := used_at h hx
  obtain ⟨P',z',hs',hc'⟩ := used_at h' hx'
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans hs'))
  exact hc.1.equal hc'.1 hx hx'

end DSA.Parameters.Trial
