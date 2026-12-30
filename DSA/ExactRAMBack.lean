/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ExactRAMComplete

@[expose] public section

namespace DSA.RAM.Exact

/-! Correctness of the reverse scan. A single chosen predecessor
per state suffices. Distinct states need never store a partial packing.
Each occurrence of a job yields the same address during replay. -/

namespace Rows
variable {n : ℕ} {R : Rows} {X : Instance (Fin n)} {h : Fin n → ℕ}
    {r p q C j k s : ℕ} {y : Fin n → ℕ} {i : Fin n} {qs : ℕ → ℕ}

theorem Trace.agree_le (u : R.Trace qs) (H : R.Layout X h)
    (hr : r ≤ s) (hs : s ≤ R.N) (hi : R.At i r j) (hl : R.At i s k) :
    digit R.K (qs r) j = digit R.K (qs s) k := by
  induction hr generalizing k with
  | refl => rw [H.unique _ hs _ _ _ hi hl]
  | @step s hrs ih =>
    obtain ⟨l,hv⟩ := H.consecutive i r s (s+1) hrs (by omega) hs ⟨j,hi⟩ ⟨k,hl⟩
    exact (ih (by omega) hv).trans (((u.2 s hs).2 k hl.1 l hv.1 hl.ne).2.1
      (hv.2.trans hl.2.symm))

theorem Trace.decode (u : R.Trace qs) (H : R.Layout X h) :
    ∃ y : Fin n → ℕ, ∀ r ≤ R.N, R.Encodes y r (qs r) := by
  have hc : ∀ i : Fin n, ∃ r j, r ≤ R.N ∧ R.At i r j := by
    intro i
    obtain ⟨r,hr,j,hj⟩ := H.cover i
    exact ⟨r,j,hr,hj⟩
  choose r j hr hj using hc
  refine ⟨fun i => digit R.K (qs (r i)) (j i),?_⟩
  intro s hs i k hk
  rcases le_total s (r i) with h | h
  · exact u.agree_le H h (hr i) hk (hj i)
  · exact (u.agree_le H h hs (hj i) hk).symm

theorem Trace.fits (u : R.Trace qs) (H : R.Layout X h)
    (d : ∀ r ≤ R.N, R.Encodes y r (qs r)) :
    X.Fits (fun i => (y i:ℝ)) (cap R.K (qs R.N)) := by
  apply H.integral.fits (ids := List.finRange n) (by simp)
  constructor
  · intro i _
    obtain ⟨r,hr,e⟩ := H.cover i
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (H.pos e).ne'
    obtain ⟨j,hj⟩ := e
    have hh := ((u.2 s hr).2 j hj.1 j hj.1 hj.ne).1
    rw [d _ hr _ _ hj,H.size _ hr _ _ hj] at hh
    exact hh.trans (u.cap_le hr)
  intro i _ l _ hil hm
  obtain ⟨r,hr,e,f⟩ := (H.meetings i l).mp hm
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (H.pos e).ne'
  obtain ⟨j,hj⟩ := e
  obtain ⟨k,hk⟩ := f
  have hne : j ≠ k := fun he => hil (hj.inj (he ▸ hk))
  have hh := ((u.2 s hr).2 j hj.1 k hk.1 hj.ne).2.2 hk.ne hne
  rw [d _ hr _ _ hj,H.size _ hr _ _ hj,d _ hr _ _ hk,H.size _ hr _ _ hk] at hh
  exact hh

def Table (R : Rows) (T : ℕ → ℕ → ℕ) :=
  ∀ r ≤ R.N, ∀ q < states R.K, R.Saved r q (T r q)

def Links (R : Rows) (T : ℕ → ℕ → ℕ) (qs : ℕ → ℕ) (r : ℕ) :=
  ∀ i ≤ r, R.Reach i (qs i) ∧ (0 < i →
    T i (qs i) = qs (i-1)+1 ∧ R.Step (i-1) (qs (i-1)) (qs i))

variable {T : ℕ → ℕ → ℕ}

theorem Table.back (ht : R.Table T) (hr : r ≤ R.N) (hq : R.Reach r q) :
    ∃ qs, qs r = q ∧ R.Links T qs r := by
  induction r generalizing q with
  | zero =>
    cases hq
    refine ⟨fun _ => 0,rfl,?_⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    exact ⟨.start,by omega⟩
  | succ r ih =>
    have hv := ht _ hr _ hq.lt
    have hp := hv.1.mpr hq
    obtain ⟨hu,hs⟩ := hv.2 hp (by omega)
    rw [Nat.add_sub_cancel] at hu hs
    obtain ⟨qs,he,hl⟩ := ih (by omega) hu
    refine ⟨Function.update qs (r+1) q,Function.update_self ..,?_⟩
    intro i hi
    by_cases hm : i = r+1
    · subst i
      rw [Function.update_self,Nat.add_sub_cancel,Function.update_of_ne (by omega : r ≠ r+1),he]
      exact ⟨hq,fun _ => ⟨by omega,hs⟩⟩
    · rw [Function.update_of_ne hm,Function.update_of_ne (by omega : i-1 ≠ r+1)]
      exact hl i (by omega)

theorem Links.trace (hl : R.Links T qs R.N) : R.Trace qs := by
  constructor
  · have hh := (hl 0 (Nat.zero_le _)).1
    generalize qs 0 = a at hh ⊢
    cases hh
    rfl
  · intro r hr
    exact ((hl _ hr).2 (by omega)).2

theorem Table.solution (ht : R.Table T) (H : R.Layout X h) (hq : R.Reach R.N q)
    (min : ∀ p, R.Reach R.N p → q ≤ p) :
    ∃ (qs : ℕ → ℕ) (y : Fin n → ℕ),
      qs R.N = q ∧ R.Links T qs R.N ∧ (∀ r ≤ R.N, R.Encodes y r (qs r)) ∧
      X.Optimal (fun i => (y i:ℝ)) (cap R.K q) := by
  obtain ⟨qs,he,hl⟩ := ht.back le_rfl hq
  obtain ⟨y,hy⟩ := hl.trace.decode H
  refine ⟨qs,y,he,hl,hy,he ▸ hl.trace.fits H hy,?_⟩
  obtain ⟨p,hp,hc⟩ := H.complete
  exact fun B hB => (Nat.cast_le.mpr (cap_mono _ (min _ hp))).trans (hc _ hB)

end Rows

end DSA.RAM.Exact
