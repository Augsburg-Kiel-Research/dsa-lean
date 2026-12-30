/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveTrialWeights
public import DSA.HomeRule

/-!
# Compatibility of transfer destinations in the final partition

Every cell with a nonzero transfer fraction contains a deposited atom.
The atom freezes at the time of its release and retains its cell for the
rest of the path. Its address supplies the witness for compatibility
with simultaneous private reservations.
-/

@[expose] public section

namespace DSA.Parameters.Trial

open Finset Reserve Time

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H) (y : ι → ℚ)

noncomputable def lastState : T.State y → List (Frame D) → T.State y
  | a,[] => a
  | a,f :: fs => lastState (T.advance y f.depth f.stops a) fs

def funded (c : Address.Cell D) : T.State y → List (Frame D) → Prop
  | _,[] => False
  | a,f :: fs => (∃ x, T.deposit y f.depth f.stops a x = some c) ∨
    funded c (T.advance y f.depth f.stops a) fs

variable {T y} {a : T.State y} {keep : Ranked ι → Bool} {fs : List (Frame D)}
    {t : ℚ} {q : Ranked ι} {c : Address.Cell D}

theorem frozen_stable (fs : List (Frame D)) {x : T.Atom y} (hf : (a.value x).frozen) :
    (T.lastState y a fs).current x = a.current x := by
  induction fs generalizing a with
  | nil => rfl
  | cons f fs ih =>
    have hh := (a.value x).frozen_forever (T.action y f.depth f.stops x) hf
    rw [← T.advance_value y _ _ _ _] at hh
    rw [lastState,ih hh.1,Mesh.State.current,Mesh.State.current,hh.2]

namespace Witness

variable (h : T.Witness y)

theorem unfunded (hn : ¬ T.funded y c a fs) (keep : Ranked ι → Bool) (L : Balance D)
    (hz : ∀ u, L u (some c) = 0) (q : Ranked ι) : h.weightAt a keep fs L q (some c) = 0 := by
  induction fs generalizing keep a L with
  | nil => rfl
  | cons f fs ih =>
    rw [funded,not_or] at hn
    have hz' (v : Fin D) :
        Reserve.advance (Scales.error (base D)) L (h.bill a keep f) v (some c) = 0 := by
      rw [Reserve.advance,Reserve.Step.fresh]
      simp only [share,hz,zero_div,mul_zero,sum_const_zero,zero_add]
      apply sum_eq_zero
      intro u _
      change ∑ x, (if (h.measure f a keep).owner a.value c x = some (u,v)
        then (T.mesh y).mass x else 0) = 0
      apply sum_eq_zero
      intro x _
      split
      · rename_i he
        exact (hn.1 ⟨x,(((h.measure f a keep).owns _ _ _ _ _).mp he).1⟩).elim
      · rfl
    rw [weightAt,ih hn.2 _ _ hz']
    cases T.send y f a keep q <;> simp [share,hz]

include h in
theorem supported (hf : T.funded y c a fs) (keep : Ranked ι → Bool)
    (ht : ∀ f ∈ fs, t ∈ f.times) :
    T.FreePoint y t c ∧ (T.lastState y a fs).present c ∧
      ∃ x ∈ (T.mesh y).fiber c.1.val c.2.val, ∀ r ∈ T.rankedAt T.root t,
        T.survivors y a keep fs r → x ∉ T.strip y r.label := by
  induction fs generalizing a keep with
  | nil => exact hf.elim
  | cons f fs ih =>
    rw [funded] at hf
    rw [lastState,survivors]
    rcases hf with ⟨x,hx⟩ | he
    · have hcov := f.covers t (ht f (by simp))
      obtain ⟨_,hfr,hei⟩ := deposit_freezes hx
      refine ⟨h.free_deposit hcov hx,⟨x,?_⟩,x,(deposit_location hx).2,?_⟩
      · rw [frozen_stable fs hfr,Mesh.State.current,hei]
        exact (deposited hx).2.symm
      · intro r hr hs
        exact avoids_deposit hcov hx hr (mem_remain.mp (survivors_subset hs)).2
    · exact ih he _ (fun g hg => ht g (List.mem_cons_of_mem _ hg))

theorem transfer_free (ht : ∀ f ∈ fs, t ∈ f.times) {first : Fin D}
    (hf : h.fraction first a keep fs q (some c) ≠ 0) :
    T.FreePoint y t c ∧ (T.lastState y a fs).present c ∧
      ∃ x ∈ (T.mesh y).fiber c.1.val c.2.val, ∀ r ∈ T.rankedAt T.root t,
        T.survivors y a keep fs r → x ∉ T.strip y r.label := by
  apply h.supported _ keep ht
  by_contra hn
  exact hf (h.unfunded hn keep _ (fun _ => rfl) q)

end Witness
end DSA.Parameters.Trial
