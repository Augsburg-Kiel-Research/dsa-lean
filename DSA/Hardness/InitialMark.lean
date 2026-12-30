/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Line
public import DSA.Hardness.HeadPrefix

@[expose] public section

/-!
# The initial full marking

Read the alternating word in increasing address order. Its rank map
marks all positions and protects both ends, including the case of
a single red request.
-/

namespace DSA.Hardness.Spacing.Line
open Finset

variable {H w h : ℕ} (s : Line H w)

private theorem word_length (h : ℕ) : (Head.alternating h).length = 2*h+1 := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [Head.alternating, List.length_cons, ih]; omega

private theorem color_at (h i : ℕ) (hi : i < (Head.alternating h).length) :
    (Head.alternating h)[i] = if i%2 = 0 then .red else .blue := by
  induction h generalizing i with
  | zero =>
    rw [word_length] at hi
    have : i = 0 := by omega
    subst i
    rfl
  | succ h ih =>
    match i with
    | 0 => rfl
    | 1 => rfl
    | i+2 =>
      have ht : i < (Head.alternating h).length := by
        simp only [Head.alternating, List.length_cons] at hi
        omega
      rw [show (i+2)%2 = i%2 by omega]
      exact ih i ht

private theorem read_color (f : ℕ → Head.Job)
    (hw : Head.word s.all f = Head.alternating h) (i : ℕ)
    (hi : i < (s.all.sort (· ≤ ·)).length) :
    f ((s.all.sort (· ≤ ·))[i]) = if i%2 = 0 then .red else .blue := by
  have bound : i < (Head.alternating h).length := by
    rw [← hw, Head.word, List.length_map]
    exact hi
  have hc := color_at h i bound
  simp only [← hw, Head.word, List.getElem_map] at hc
  exact hc

/-- All indices of an alternating terminal word form one marked list. -/
theorem initial_mark (f : ℕ → Head.Job)
    (hf : ∀ x ∈ s.all, (f x = .red ↔ x ∈ s.red) ∧ (f x = .blue ↔ x ∈ s.blue))
    (hw : Head.word s.all f = Head.alternating h) :
    ∃ d : s.Mark (2*h+1), d.kept = range (2*h+1) := by
  have card : s.all.card = 2*h+1 := by
    simpa only [Head.word, List.length_map, length_sort, word_length] using
      congrArg List.length hw
  let pos := fun i : ℕ => if hi : i < 2*h+1 then s.all.orderEmbOfFin card ⟨i,hi⟩ else 0
  have at_rank (i : ℕ) (hi : i < 2*h+1) :
      pos i = s.all.orderEmbOfFin card ⟨i,hi⟩ := by simp only [pos, dite_eq_left hi]
  have present (i : ℕ) (hi : i < 2*h+1) : pos i ∈ s.all := by
    rw [at_rank i hi]
    exact orderEmbOfFin_mem _ _ _
  have ordered {i j : ℕ} (hi : i < 2*h+1) (hj : j < 2*h+1) (lt : i < j) : pos i < pos j := by
    rw [at_rank i hi, at_rank j hj]
    exact (s.all.orderEmbOfFin card).strictMono (show (⟨i,hi⟩ : Fin (2*h+1)) < ⟨j,hj⟩ from lt)
  have mono {i j : ℕ} (hi : i < 2*h+1) (hj : j < 2*h+1) (le : i ≤ j) : pos i ≤ pos j := by
    rcases le.eq_or_lt with rfl | lt
    · exact le_rfl
    · exact (ordered hi hj lt).le
  have covers (z : ℕ) (hz : z ∈ s.all) : ∃ i < 2*h+1, pos i = z := by
    have hr : z ∈ Set.range (s.all.orderEmbOfFin card) := by
      rw [range_orderEmbOfFin]
      exact hz
    obtain ⟨i, rfl⟩ := hr
    exact ⟨i.val, i.isLt, at_rank i.val i.isLt⟩
  have label (i : ℕ) (hi : i < 2*h+1) :
      f (pos i) = if i%2 = 0 then .red else .blue := by
    rw [at_rank i hi, orderEmbOfFin_apply]
    exact s.read_color f hw i _
  refine ⟨⟨range (2*h+1), pos, Subset.rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro i hi j hj e
    rcases lt_trichotomy i j with lt | eq | gt
    · exact ((ordered (mem_range.mp hi) (mem_range.mp hj) lt).ne e).elim
    · exact eq
    · exact ((ordered (mem_range.mp hj) (mem_range.mp hi) gt).ne e.symm).elim
  · intro i hi he
    have ht := mem_range.mp hi
    exact (hf _ (present i ht)).1.mp (by simpa [he] using label i ht)
  · intro i hi he
    have ht := mem_range.mp hi
    exact (hf _ (present i ht)).2.mp (by simpa [he] using label i ht)
  · intro i hi hj
    have ht := mem_range.mp hi
    have hu := mem_range.mp hj
    have lt := ordered ht hu (Nat.lt_succ_self i)
    refine ⟨?_, ?_⟩
    · have hsep := s.apart _ (present i ht) _ (present (i+1) hu) lt.ne
      unfold Separate at hsep
      omega
    · intro z hz
      obtain ⟨k,hk,rfl⟩ := covers z hz
      rcases le_or_gt k i with le | gt
      · exact Or.inl (mono hk ht le)
      · exact Or.inr (mono hu hk gt)
  · intro h0 z hz
    obtain ⟨k,hk,rfl⟩ := covers z hz
    exact mono (mem_range.mp h0) hk (Nat.zero_le k)
  · intro he z hz
    obtain ⟨k,hk,rfl⟩ := covers z hz
    exact mono hk (mem_range.mp he) (by omega)

theorem initial_ends (h : ℕ) : Trimming.ends (range (2*h+1)) {0} {2*h} = 0 := by
  have l : Trimming.left (range (2*h+1)) {0} = ∅ := by
    ext i
    simp [Trimming.left]
    omega
  have r : Trimming.right (range (2*h+1)) {2*h} = ∅ := by
    ext i
    simp [Trimming.right]
    omega
  simp [Trimming.ends, l, r]

end DSA.Hardness.Spacing.Line
