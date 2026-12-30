/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveBands

/-!
# Which addresses are charged against a threshold tail?

Refine the finite family of intervals in one slot at all their endpoints.
An atom then has a fixed width throughout a path. While available it
carries the threshold, and after freezing it carries the frozen index.
Both values certify membership in the corresponding tail. This includes
addresses that freeze on the very step where they cross the threshold.
-/

@[expose] public section

namespace DSA.Reserve

open Finset

variable {K X T A : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {D : ℕ}

inductive Point (D : ℕ)
  | available (u : Fin D)
  | frozen (j : Fin D)
  deriving DecidableEq

namespace Point

def level : Point D → Fin D
  | available u => u
  | frozen j => j

/-- The old draw j is tested against the new threshold v. -/
def update : Point D → Fin D → Option (Fin D) → Point D
  | frozen i, _, _ => frozen i
  | available _, j, none => frozen j
  | available _, j, some v => if j < v then frozen j else available v

theorem level_mono {r : Point D} {j : Fin D} {v : Option (Fin D)}
    (hj : r.level ≤ j) (hv : reaches r.level v) :
    r.level ≤ (r.update j v).level := by
  cases r with
  | frozen i => exact le_rfl
  | available u =>
    cases v with
    | none => exact hj
    | some v =>
      simp only [update]
      split
      · exact hj
      · exact hv

/-- A new certificate above q requires the old index to reach q even when
the new state is frozen. -/
theorem crossing_witness {r : Point D} {j q : Fin D} {v : Option (Fin D)}
    (h₁ : r.level < q) (h₂ : q ≤ (r.update j v).level) :
    r = available r.level ∧ reaches q v ∧ q ≤ j := by
  cases r with
  | frozen i => exact False.elim (not_le.mpr h₁ h₂)
  | available u =>
    refine ⟨rfl, ?_⟩
    cases v with
    | none => exact ⟨trivial, h₂⟩
    | some v =>
      simp only [update] at h₂
      split at h₂
      · rename_i h
        exact ⟨le_trans h₂ h.le, h₂⟩
      · rename_i h
        exact ⟨h₂, le_trans h₂ (le_of_not_gt h)⟩

def contribution (w : K) (q : Fin D) (r : Point D) :=
  if q ≤ r.level then w else 0

def passes (w : K) (q : Fin D) (r : Point D) (j : Fin D)
    (k : Option (Fin D)) (u : Fin D) (v : Option (Fin D)) :=
  if r = available u ∧ k = v ∧ q ≤ j then w else 0

def hit (w : K) (q : Fin D) (r : Point D) (j : Fin D)
    (k : Option (Fin D)) (u : Fin D) (v : Option (Fin D)) :=
  if u < q ∧ reaches q v then passes w q r j k u v else 0

theorem count_once {w : K} (hw : 0 ≤ w) (q : Fin D) (r : Point D)
    (j : Fin D) (k : Option (Fin D)) :
    contribution w q (r.update j k) ≤ contribution w q r + ∑ u, ∑ v, hit w q r j k u v := by
  have hn (u v) : 0 ≤ hit w q r j k u v := by
    unfold hit passes
    split_ifs <;> first | exact hw | exact le_rfl
  have ht : 0 ≤ ∑ u, ∑ v, hit w q r j k u v :=
    sum_nonneg fun u _ => sum_nonneg fun v _ => hn u v
  by_cases h₂ : q ≤ (r.update j k).level
  · rw [contribution, ite_eq_left h₂]
    rcases lt_or_ge r.level q with h₁ | h₁
    · obtain ⟨ha,hk,hj⟩ := crossing_witness h₁ h₂
      rw [contribution, ite_eq_right (not_le.mpr h₁), zero_add]
      have h := single_le_sum (f := fun u => ∑ v, hit w q r j k u v)
        (fun u _ => sum_nonneg fun v _ => hn u v) (mem_univ r.level)
      apply le_trans _ h
      apply le_trans _ (single_le_sum (f := hit w q r j k r.level)
        (fun v _ => hn r.level v) (mem_univ k))
      rw [hit, ite_eq_left ⟨h₁,hk⟩, passes, ite_eq_left ⟨ha,rfl,hj⟩]
    · rw [contribution, ite_eq_left h₁]
      exact le_add_of_nonneg_right ht
  · rw [contribution, ite_eq_right h₂]
    apply add_nonneg _ ht
    unfold contribution
    split <;> first | exact hw | exact le_rfl

end Point

variable [Fintype A]

def high (w : A → K) (q : Fin D) (r : A → Point D) :=
  ∑ a, Point.contribution (w a) q (r a)

/-- The pass matrix in the tests counts the actual old indices. Atoms
already frozen are ignored. Index and cutoff at these atoms may always
be set to the frozen index without affecting the update. -/
structure Transition (w : A → K) (r r' : A → Point D) (b : Sample K X T D) where
  index : A → Fin D
  cutoff : A → Option (Fin D)
  index_ge : ∀ a, (r a).level ≤ index a
  cutoff_ge : ∀ a, reaches (r a).level (cutoff a)
  result : ∀ a, r' a = (r a).update (index a) (cutoff a)
  passing : ∀ u v q, b.passing u v q =
    ∑ a, Point.passes (w a) q (r a) (index a) (cutoff a) u v

variable {w : A → K} {r r' : A → Point D} {b : Sample K X T D}

theorem Transition.high_le (m : Transition w r r' b) (hw : ∀ a, 0 ≤ w a) (q : Fin D) :
    high w q r' ≤ high w q r + b.crossing q := by
  let f := fun a => Point.hit (w a) q (r a) (m.index a) (m.cutoff a)
  have hc : b.crossing q = ∑ a, ∑ u, ∑ v, f a u v := by
    rw [sum_comm (f := fun a u => ∑ v, f a u v)]
    apply sum_congr rfl
    intro u _
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    simp only [f, Sample.hit, m.passing, Point.hit, sum_ite_irrel, sum_const_zero]
  rw [hc, high, high, ← sum_add_distrib]
  apply sum_le_sum
  intro a _
  rw [m.result a]
  exact Point.count_once (hw a) q _ _ _

/-- One complete history of atom states along the sequence of tests. -/
inductive History (w : A → K) :
    (A → Point D) → List (Sample K X T D × T) → (A → Point D) → Prop
  | nil (r : A → Point D) : History w r [] r
  | cons {r r' r'' : A → Point D} {b : Sample K X T D} {t : T}
      {tail : List (Sample K X T D × T)} :
      Transition w r r' b → History w r' tail r'' → History w r ((b,t) :: tail) r''

variable {path : List (Sample K X T D × T)}

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem History.monotone (h : History w r path r') (a : A) :
    (r a).level ≤ (r' a).level := by
  induction h with
  | nil => exact le_rfl
  | cons m _ ih =>
    apply le_trans _ ih
    rw [m.result a]
    exact Point.level_mono (m.index_ge a) (m.cutoff_ge a)

theorem History.balance (h : History w r path r') (hw : ∀ a, 0 ≤ w a) (q : Fin D) :
    high w q r' ≤ high w q r + Sample.crossings q path := by
  induction h with
  | nil => rw [Sample.crossings, add_zero]
  | cons m _ ih =>
    rw [Sample.crossings]
    linarith [m.high_le hw q]

theorem History.counted_bound {first : Fin D} (hf : first.val = 0)
    (h : History w (fun _ => Point.available first) path r')
    (hw : ∀ a, 0 ≤ w a) (h₁ : ∑ a, w a ≤ 1) (q : Fin D) :
    high w q r' ≤ Sample.counted q path := by
  unfold Sample.counted
  split
  · apply le_trans _ h₁
    apply sum_le_sum
    intro a _
    unfold Point.contribution
    split <;> first | exact hw a | exact le_rfl
  · rename_i hq
    have hlt : ¬ q ≤ first := by rw [Fin.le_def, hf]; omega
    simpa [high, Point.contribution, Point.level, hlt] using h.balance hw q

section Envelopes

variable {I : Type*} [Fintype I]

/-- Classify the tested envelopes by the least available threshold in them. -/
def classMass (threshold : I → Fin D) (height : I → K) (u : Fin D) :=
  ∑ i, if threshold i = u then height i else 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem classMass_upper (threshold : I → Fin D) (height : I → K) (q : Fin D) :
    upperMass (classMass threshold height) q =
      ∑ i, if q ≤ threshold i then height i else 0 := by
  unfold upperMass classMass
  simp_rw [ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (threshold i)]
  · simp
  · intro u _ hne
    simp [Ne.symm hne]
  · simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem classMass_charge (threshold : I → Fin D) (height : I → K) :
    (∑ u, rate u * classMass threshold height u) =
      ∑ i, rate (threshold i) * height i := by
  simp only [classMass, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [mul_ite]

variable [DecidableEq I]

/-- The owner of an atom is unique because the tested envelopes are
disjoint at the slot. The threshold check may be made at any earlier
state in the history. -/
theorem envelope_coverage (hw : ∀ a, 0 ≤ w a)
    (threshold : I → Fin D) (height : I → K) (owner : A → Option I)
    (hc : ∀ i, height i ≤ ∑ a, if owner a = some i then w a else 0)
    (hl : ∀ a i, owner a = some i → threshold i ≤ (r' a).level) (q : Fin D) :
    upperMass (classMass threshold height) q ≤ high w q r' := by
  rw [classMass_upper]
  have hi (i : I) : (if q ≤ threshold i then height i else 0) ≤
      ∑ a, if owner a = some i ∧ q ≤ threshold i then w a else 0 := by
    by_cases h : q ≤ threshold i
    · simpa [h] using hc i
    · simp [h]
  apply (sum_le_sum (s := univ) (fun i _ => hi i)).trans
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  have hn : 0 ≤ Point.contribution (w a) q (r' a) := by
    unfold Point.contribution
    split <;> first | exact hw a | exact le_rfl
  cases ho : owner a with
  | none => simpa using hn
  | some i =>
    rw [sum_eq_single i]
    · by_cases h : q ≤ threshold i
      · simp [Point.contribution, h, h.trans (hl a i ho)]
      · simpa [h] using hn
    · intro j _ hne
      simp [Ne.symm hne]
    · simp

/-- Each address in a tested envelope was above its threshold at the
source of that draw. The threshold test includes addresses already frozen.
Only the prefix up to that source varies among different envelopes. -/
theorem History.band [Fintype X] [Fintype T] [Nonempty T] {first : Fin D}
    (hf : first.val = 0) (hist : History w (fun _ => Point.available first) path r')
    (hw : ∀ a, 0 ≤ w a) (h₁ : ∑ a, w a ≤ 1)
    {allowed : Fin D → X → Prop} {S : K} (hS : (D : K) + 1 ≤ S)
    (hlen : (path.length : K) ≤ S)
    (hr : Sample.Run allowed ((1/S) ^ 4) (initial first) path)
    (threshold : I → Fin D) (height : I → K) (owner : A → Option I)
    (hn : ∀ i, 0 ≤ height i)
    (hc : ∀ i, height i ≤ ∑ a, if owner a = some i then w a else 0)
    (hl : ∀ i, ∃ left right state, path = left ++ right ∧ History w state right r' ∧
      ∀ a, owner a = some i → threshold i ≤ (state a).level) :
    (∑ i, rate (threshold i) * height i) ≤ 6 / (D + 1 : K) := by
  have above (a i) (ha : owner a = some i) : threshold i ≤ (r' a).level := by
    obtain ⟨_,_,_,_,hsub,hpass⟩ := hl i
    exact (hpass a ha).trans (hsub.monotone a)
  rw [← classMass_charge]
  apply hr.band hf hS hlen
  · intro u
    apply sum_nonneg
    intro i _
    split <;> first | exact hn i | exact le_rfl
  · intro q
    exact (envelope_coverage hw threshold height owner hc above q).trans
      (hist.counted_bound hf hw h₁ q)

end Envelopes

end DSA.Reserve
