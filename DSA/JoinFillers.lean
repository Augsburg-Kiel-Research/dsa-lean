/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinPeaks
public import DSA.JoinRaise

@[expose] public section

/-!
# One queue of one-slot filler pairs

At each integral slot add as many pairs as the unused part of the
peak permits. The split instance contains only units. Its peak and
optimum coincide with the original peak.
-/

namespace DSA.Join.Phases.Schedule
open Finset
open scoped Classical

variable {α : Type} [Fintype α] {m R : ℕ} (T : Schedule α m R)

def fill (s : ℕ) := (T.peak - (T.live s).card)/2

abbrev Pair := Σ s : Fin (R*m+1), Fin (T.fill s)
abbrev Padded := Together α T.Pair Empty

def beginAt : T.Padded → ℕ :=
  Sum.elim T.start (Sum.elim (fun p => p.1.val) Empty.elim)
def endAt : T.Padded → ℕ :=
  Sum.elim T.stop (Sum.elim (fun p => p.1.val+1) Empty.elim)
def height : T.Padded → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 2) Empty.elim)

def joined : Instance T.Padded where
  start i := T.beginAt i
  stop i := T.endAt i
  height i := T.height i
  valid i := by
    suffices T.beginAt i < T.endAt i by exact_mod_cast this
    rcases i with i|i|i
    · exact T.valid i
    · exact Nat.lt_succ_self _
    · exact i.elim
  pos i := by
    rcases i with i|i|i <;> simp [height]
    exact i.elim

theorem pair_height (p) : T.joined.height (.inr (.inl p)) = 2 := by simp [joined,height]

theorem formed : Formed (cut T.joined) T.joined joinTag := cut_join T.pair_height

def label : T.Padded → Option α :=
  Sum.elim some (fun _ => none)

theorem one_queue : Queue.Compatible T.joined T.label ∧
    Queue.Compatible (cut T.joined) (T.label ∘ joinTag) := by
  have hh : Queue.Compatible T.joined T.label := by
    rintro (i|i|i) (j|j|j) he <;> try exact i.elim
    all_goals try exact j.elim
    all_goals simp [label] at he
    · subst j; simp
    · simp [joined,height,beginAt,endAt]
      omega
  refine ⟨hh,cut_queue hh ?_⟩
  rintro (i|i|i) j h
  · cases h
  · exact ⟨_,rfl⟩
  · exact i.elim

theorem pair_active (p : T.Pair) (s : ℕ) :
    T.joined.Active (.inr (.inl p)) s ↔ p.1.val = s := by
  change ((p.1.val:ℚ) ≤ s ∧ (s:ℚ) < ((p.1.val+1:ℕ):ℚ)) ↔ p.1.val = s
  exact_mod_cast (show (p.1.val ≤ s ∧ s < p.1.val+1) ↔ p.1.val = s by omega)

theorem unit_active (i : α) (s : ℕ) : T.joined.Active (.inl i) s ↔ i ∈ T.live s := by
  simp [joined,Instance.Active,beginAt,endAt]

theorem padded_floor {t : ℚ} (ht : 0 ≤ t) (i) :
    T.joined.Active i t ↔ T.joined.Active i (⌊t⌋₊ : ℚ) := by
  simp [Instance.Active,joined,Nat.le_floor_iff ht,← not_le]

theorem filler_count (s : Fin (R*m+1)) :
    (univ.filter (fun p : T.Pair => p.1.val = s.val)).card = T.fill s := by
  let f : Fin (T.fill s) → T.Pair := fun i => ⟨s,i⟩
  have he : univ.filter (fun p : T.Pair => p.1.val = s.val) = univ.image f := by
    ext ⟨t,i⟩
    rw [mem_filter,and_iff_right (mem_univ _),mem_image]
    constructor
    · intro he
      have hh : t = s := Fin.ext he
      subst t
      exact ⟨i,mem_univ _,rfl⟩
    · rintro ⟨j,_,hj⟩
      exact (congrArg (fun p : T.Pair => p.1.val) hj).symm
  rw [he,card_image_of_injective _ (by intro i j h; simpa [f] using h),card_univ,Fintype.card_fin]

theorem padded_load (s : Fin (R*m+1)) :
    T.joined.load s = ((T.live s).card : ℚ) + T.fill s * 2 := by
  rw [Instance.load,Instance.live,sum_filter,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [T.pair_active,T.unit_active,T.pair_height]
  have hu (i : α) : T.joined.height (.inl i) = 1 := by simp [joined,height]
  simp only [hu,← sum_filter,sum_of_isEmpty,add_zero]
  rw [sum_const,sum_const,T.filler_count]
  simp [nsmul_eq_mul,live]

theorem window (i : T.Padded) : T.beginAt i < R*m+1 := by
  rcases i with i|i|i
  · exact (T.valid i).trans_le (((T.stop_le i).trans (Nat.mul_le_mul_right m
      (T.bound i))).trans (Nat.le_succ _))
  · exact i.1.isLt
  · exact i.elim

theorem padded_peak : T.joined.peak = T.peak := by
  apply le_antisymm
  · rw [Instance.peak]
    apply max'_le
    intro x hx
    rcases mem_insert.mp hx with rfl|hs
    · exact Nat.cast_nonneg _
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hs
      let s : Fin (R*m+1) := ⟨_,T.window i⟩
      change T.joined.load (s.val : ℚ) ≤ _
      rw [T.padded_load]
      have := T.live_le s
      exact_mod_cast (show (T.live s).card + T.fill s * 2 ≤ T.peak by unfold fill; omega)
  · rw [← T.peak_eq,Instance.peak]
    apply max'_le
    intro x hx
    rcases mem_insert.mp hx with rfl|hs
    · exact T.joined.peak_nonneg
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hs
      let s : Fin (R*m+1) := ⟨_,T.window (.inl i)⟩
      change T.instanceOf.load (s.val : ℚ) ≤ _
      rw [T.load]
      exact le_trans (b := T.joined.load s) (by rw [T.padded_load]; simp)
        (T.joined.load_le_peak _)

theorem split_unit (i) : (cut T.joined).height i = 1 := by
  rcases i with i|i|i
  · simp [cut,joined,height]
  · rfl
  · exact i.elim

theorem split_optimum : opt (cut T.joined) = T.peak := by
  let X := cut T.joined
  have he : X.peak = T.peak := T.formed.peak.symm.trans T.padded_peak
  have hu : ∀ i, X.height i = 1 := T.split_unit
  apply le_antisymm
  · obtain ⟨c,hc,hn⟩ := X.coloring univ T.peak (X.card_live_le (fun i => (hu i).ge) he.le)
    have step (i) (k : ℕ) (hl : c i < k) : (c i : ℝ) + X.height i ≤ k := by
      rw [hu]
      exact_mod_cast (show c i+1 ≤ k from hl)
    exact opt_le (X := X) ⟨fun i => c i,Nat.cast_nonneg _,fun i => Nat.cast_nonneg _,
      fun i => step i _ (hc i (mem_univ _)),fun i j h hm =>
        (lt_or_gt_of_ne (hn i (mem_univ _) j (mem_univ _) h hm)).imp (step i _) (step j _)⟩
  · simpa only [he,Rat.cast_natCast] using peak_le_opt X

end DSA.Join.Phases.Schedule
