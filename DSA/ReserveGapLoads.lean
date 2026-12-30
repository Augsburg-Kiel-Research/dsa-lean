/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveFrames

/-!
# Actual active heights charged to the reserve

The sample takes its maxima by pairs, whereas a single request receives
a vector depending only on the source threshold. The identities here
convert the demand array back to a sum over active ranked requests.
-/

@[expose] public section

namespace DSA.Parameters.Trial

open Finset Reserve Time

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H) (y : ι → ℚ) (f : Frame D) (a : T.State y)
    (keep : Ranked ι → Bool)

noncomputable def send (q : Ranked ι) : Option (Fin D) :=
  if f.depth ≤ q.depth ∧ keep q then
    (T.claim y f.depth f.stops a q).map Prod.fst else none

noncomputable def remain (q : Ranked ι) := keep q && (T.send y f a keep q).isNone

variable {T y f a keep} {q : Ranked ι} {u : Fin D}

theorem mem_remain : T.remain y f a keep q ↔
    keep q ∧ (f.depth ≤ q.depth → T.claim y f.depth f.stops a q = none) := by
  by_cases hd : f.depth ≤ q.depth <;> by_cases hk : keep q <;>
    simp [remain,send,hd,hk]

theorem Witness.sent_size (h : T.Witness y) {t : ℚ} (ht : t ∈ f.times)
    (hq : q ∈ T.rankedAt T.root t) (hs : T.send y f a keep q = some u) :
    T.rounded.height q.label ≤ Scales.β (base D) * Scales.w (base D) u.val := by
  unfold send at hs
  split at hs
  · rename_i hle
    cases he : T.claim y f.depth f.stops a q with
    | none => simp [he] at hs
    | some p =>
      obtain ⟨i,b⟩ := p
      simp only [he,Option.map_some,Option.some.injEq] at hs
      subst i
      exact h.claim_size (f.covers t ht) hq hle.1 he
  · contradiction

variable (f a keep)

theorem one_charge (q : Ranked ι) (u : Fin D) :
    (∑ v, ∑ b ∈ T.usedSet y f.depth f.stops a u v,
      if f.depth ≤ q.depth ∧ keep q ∧ T.claim y f.depth f.stops a q = some (u,b)
      then T.rounded.height q.label else 0) =
    if T.send y f a keep q = some u then T.rounded.height q.label else 0 := by
  by_cases h : f.depth ≤ q.depth ∧ keep q
  · unfold send
    rw [ite_eq_left h]
    cases he : T.claim y f.depth f.stops a q with
    | none => simp
    | some p =>
      obtain ⟨i,b⟩ := p
      by_cases hi : i = u
      · subst i
        have hb : T.used y f.depth f.stops a u b.1 b.2 := (picked he).1
        simp [h.1,h.2,mem_usedSet,hb]
      · simp [hi]
  · simp [send,h,← and_assoc]

theorem Witness.demand_eq (h : T.Witness y) (t : ↥T.root.times) (ht : t.val ∈ f.times)
    (u : Fin D) :
    ((h.measure f a keep).sample a.value (T.mesh y).mass).demand (some t) u =
      ∑ q ∈ T.rankedAt T.root t.val, if T.send y f a keep q = some u
        then T.rounded.height q.label else 0 := by
  classical
  change (∑ v, ∑ b ∈ T.usedSet y f.depth f.stops a u v,
    ∑ q ∈ T.transfersAt y f.depth f.stops a keep (f.view (some t)) u b,
      T.rounded.height q.label) = _
  rw [f.view_same t ht]
  simp only [transfersAt,sum_filter]
  rw [show (∑ q ∈ T.rankedAt T.root t.val, if T.send y f a keep q = some u
          then T.rounded.height q.label else 0) =
      ∑ q ∈ T.rankedAt T.root t.val, ∑ v, ∑ b ∈ T.usedSet y f.depth f.stops a u v,
        if f.depth ≤ q.depth ∧ keep q ∧ T.claim y f.depth f.stops a q = some (u,b)
          then T.rounded.height q.label else 0 by
    exact sum_congr rfl fun q _ => (one_charge f a keep q u).symm]
  rw [sum_comm (s := T.rankedAt T.root t.val)]
  exact sum_congr rfl fun v _ => sum_comm

theorem Witness.charge_eq (h : T.Witness y) (t : ↥T.root.times) (ht : t.val ∈ f.times)
    (L : Inventory ℚ (Address.Cell D) D) (c : Address.Shared D) :
    charge L (((h.measure f a keep).sample a.value (T.mesh y).mass).demand (some t)) c =
      ∑ q ∈ T.rankedAt T.root t.val, T.rounded.height q.label *
        Option.elim (T.send y f a keep q) 0 (fun u => share L u c) := by
  unfold charge
  simp_rw [h.demand_eq f a keep t ht, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  cases T.send y f a keep q <;> simp [ite_mul]

end DSA.Parameters.Trial
