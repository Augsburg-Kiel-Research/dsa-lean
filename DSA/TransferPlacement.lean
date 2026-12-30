/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.TransferRound

@[expose] public section

/-!
# Interleaving home placements and rounded transfers

The home contribution is unchanged. For transfers, rounding only uses
supported destinations and spends at most the extra room in rankedLimit.
-/

namespace DSA.Parameters.Trial
open Address Time Finset

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {I : Finset (Ranked ι)}
    {w : Ranked ι → Shared D → ℚ} {t : ℚ} {y : ι → ℚ} {q : Ranked ι}

noncomputable def staying (T : Trial X D H) (I : Finset (Ranked ι)) (t : ℚ) :
    Finset (Ranked ι) := by
  classical
  exact (T.rankedAt T.root t).filter fun q => q ∉ I

theorem mem_staying : q ∈ T.staying I t ↔ q ∈ T.rankedAt T.root t ∧ q ∉ I := by
  classical
  exact mem_filter

noncomputable def joint (I : Finset (Ranked ι)) (g : Ranked ι → Choice D)
    (f : Ranked ι → Shared D) (q : Ranked ι) : Choice D := by
  classical
  exact if q ∈ I then .inl (f q) else g q

def placedMass (T : Trial X D H) (Q : Finset (Ranked ι)) (g : Ranked ι → Choice D)
    (c : Shared D) := ∑ q ∈ Q, if g q = .inl c then T.rounded.height q.label else 0

def transferMass (T : Trial X D H) (Q : Finset (Ranked ι)) (w : Ranked ι → Shared D → ℚ)
    (c : Shared D) := ∑ q ∈ Q, T.rounded.height q.label * w q c

theorem joint_sum (T : Trial X D H) (I : Finset (Ranked ι)) (t : ℚ)
    (g : Ranked ι → Choice D) (f : Ranked ι → Shared D) (c : Shared D) :
    T.placedMass (T.rankedAt T.root t) (joint I g f) c =
      T.placedMass (T.staying I t) g c +
        ∑ q ∈ T.activePart I t, if f q = c then T.rounded.height q.label else 0 := by
  classical
  have he : T.activePart I t = (T.rankedAt T.root t).filter fun q => q ∈ I := by
    ext q
    rw [activePart_mem,mem_filter,and_comm]
  rw [he,placedMass,placedMass,staying,sum_filter,sum_filter,← sum_add_distrib]
  exact sum_congr rfl fun q _ => by by_cases h : q ∈ I <;> simp [joint,h]

theorem joint_limit {c : Shared D} {g : Ranked ι → Choice D} {f : Ranked ι → Shared D}
    (hc : T.placedMass (T.staying I t) g c + T.transferMass (T.activePart I t) w c ≤
      fractionalLimit c)
    (hr : (∑ q ∈ T.activePart I t, if f q = c then T.rounded.height q.label else 0) ≤
        (1+error D/16) * T.transferMass (T.activePart I t) w c + error D * scaleOf c / 1000) :
    T.placedMass (T.rankedAt T.root t) (joint I g f) c ≤ rankedLimit c := by
  have he := error_pos T.large
  have hn : 0 ≤ T.placedMass (T.staying I t) g c :=
    sum_nonneg fun q _ => by split; exact (T.rounded.pos _).le; exact le_rfl
  rw [joint_sum]
  apply le_trans _ (absorb_slack T.large c)
  linarith [mul_nonneg he.le hn,mul_le_mul_of_nonneg_left hc he.le]

theorem Witness.assemble (h : T.Witness y) (a : ℚ → T.State y)
    (hI : I ⊆ T.ranks) (hw : ∀ q ∈ I, T.ValidWeights q (w q))
    (hk : ∀ t ∈ T.root.times, ((T.activePart I t).image w).card ≤ stages D * D)
    (g : Ranked ι → Choice D)
    (hl : ∀ q ∈ T.ranks, q ∉ I → legal (T.rounded.height q.label) (g q))
    (hp : ∀ t ∈ T.root.times, ∀ q ∈ T.staying I t, ∀ u, g q = .inr u →
      T.Private y (a t) q.label u)
    (hs : ∀ t ∈ T.root.times, ∀ q ∈ T.staying I t, ∀ c, g q = .inl (some c) →
      (a t).present c ∧ T.strip y q.label ⊆ (T.mesh y).fiber c.1.val c.2.val)
    (htf : ∀ t ∈ T.root.times, ∀ q ∈ T.activePart I t, ∀ c, 0 < w q (some c) →
      T.FreePoint y t c ∧ (a t).present c ∧
        ∃ x ∈ (T.mesh y).fiber c.1.val c.2.val, ∀ r ∈ T.staying I t, ∀ u, g r = .inr u → x ∉ T.strip y r.label)
    (hcost : ∀ t ∈ T.root.times, ∀ c, T.placedMass (T.staying I t) g c +
      T.transferMass (T.activePart I t) w c ≤ fractionalLimit c) :
    ∃ b z, T.GridPlacement b z := by
  classical
  obtain ⟨f,hf,hr⟩ := round_all hI hw hk
  have fix (t : ℚ) (ht : t ∈ T.root.times) (q : Ranked ι) (hq : q ∈ T.rankedAt T.root t)
      (u : Fixed D) (he : joint I g f q = .inr u) :
      q ∈ T.staying I t ∧ T.Private y (a t) q.label u := by
    by_cases hm : q ∈ I
    · simp [joint,hm] at he
    have hh := mem_staying.mpr ⟨hq,hm⟩
    exact ⟨hh,hp t ht q hh u (by simpa [joint,hm] using he)⟩
  have share (t : ℚ) (ht : t ∈ T.root.times) (q : Ranked ι) (hq : q ∈ T.rankedAt T.root t)
      (c : Cell D) (he : joint I g f q = .inl (some c)) :
      T.FreePoint y t c ∧ (a t).present c ∧
        ∃ x ∈ (T.mesh y).fiber c.1.val c.2.val, ∀ r ∈ T.rankedAt T.root t,
          r ≠ q → ∀ u, joint I g f r = .inr u → x ∉ T.strip y r.label := by
    by_cases hm : q ∈ I
    · have he' : f q = some c := by simpa [joint,hm] using he
      obtain ⟨hl,hc,x,hx,hn⟩ := htf t ht q (activePart_mem.mpr ⟨hm,hq⟩) c
        (he' ▸ hf q hm)
      exact ⟨hl,hc,x,hx,fun r hq _ u he => by
        have hm := (fix t ht r hq u he).1
        exact hn r hm u (by simpa [joint,(mem_staying.mp hm).2] using he)⟩
    obtain ⟨hc,sub⟩ := hs t ht q (mem_staying.mpr ⟨hq,hm⟩) c (by simpa [joint,hm] using he)
    obtain ⟨x,hx⟩ := h.nonempty_strip q.label
    have hh := sub hx
    rw [(T.mesh y).fiber_eq] at hh
    obtain ⟨hl,hu⟩ := (T.mesh y).mem_segment.mp hh
    obtain ⟨hb,ha⟩ := (T.mem_strip y).mp hx
    exact ⟨h.free_home hq hl hu hb ha,hc,x,sub hx,fun r hr hn _ _ =>
      disjoint_left.mp (h.ranked_apart hq hr hn.symm) hx⟩
  refine ⟨joint I g f,?_⟩
  apply h.add_large
  · intro q hq
    by_cases hm : q ∈ I
    · rw [joint,ite_eq_left hm]
      exact (hw q hm).legal hq (hf q hm)
    · rw [joint,ite_eq_right hm]
      exact hl q hq hm
  · intro t ht q hq r hr hn
    exact h.compatible (a := a t) (g := joint I g f) (Subset.refl _)
      (fun q hq u he => (fix t ht q hq u he).2)
      (fun q hq c he => (share t ht q hq c he).2) hq hr hn
  · intro t ht c
    exact joint_limit (hcost t ht c) (hr c t ht)
  · exact fun t ht q hq u he => (fix t ht q hq u he).2.inside
  · exact fun t ht q hq c he => (share t ht q hq c he).1

end DSA.Parameters.Trial
