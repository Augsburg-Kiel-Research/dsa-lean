/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.TwoCompilePeak
public import DSA.Hardness.TwoRead
public import DSA.Hardness.TwoSeat
public import DSA.Hardness.Heights

@[expose] public section

/-!
# Width 84 tests using only the two even heights

Run the width 14 test with heights 3 and 4. Multiplying all heights and
all local offsets by six keeps its timetable and gives a layout of width 84.
At a required checkpoint each underfull room now wastes at least six
cells. This allows the longer swap protocol without increasing the
loss bound of the four-height construction.
-/

namespace DSA.Hardness.GridFour
open Finset

def sixfold {I : Type} (S : Prefix I) : Prefix I where
  T := S.T
  start := S.start
  stop := S.stop
  height i := 6*S.height i
  red := S.red
  valid := S.valid
  pos i := Nat.mul_pos (by decide) (S.pos i)
  endBy := S.endBy

variable {m q L : ℕ} (v W : Fin 3 → Fin m → Fin q)

def calendar (L : ℕ) (hm : 0 < m) :=
  Two.compile (Two.steps (Two.program v W L)) q 3 hm (by decide)

def tests (L : ℕ) (hm : 0 < m) := sixfold (calendar v W L hm).tape

theorem jobs (L : ℕ) (hm : 0 < m) :
    Fintype.card (calendar v W L hm).Job = (84*L+24)*m :=
  Two.program_jobs v W L 3 hm (by decide)

theorem sixfold_T {I : Type} (S : Prefix I) : (sixfold S).T = S.T := rfl

theorem slots (L : ℕ) (hm : 0 < m) :
    (tests v W L hm).T+1 = 84*L*m+25 := by
  rw [tests,sixfold_T,calendar]
  exact Two.program_slots v W L 3 hm (by decide)

theorem checkpoints (L : ℕ) (hm : 0 < m) :
    (calendar v W L hm).last+1 = 84*L+21 :=
  Two.program_checkpoints v W L 3 hm (by decide)

theorem heights (L : ℕ) (hm : 0 < m) :
    (tests v W L hm).heights = {18,24} := by
  let C := calendar v W L hm
  ext n
  rw [Prefix.mem_heights, mem_insert, mem_singleton]
  constructor
  · rintro ⟨i,rfl⟩
    have h : 3 ≤ C.tape.height i ∧ C.tape.height i ≤ 4 :=
      Two.compile_bounds _ q 3 hm (by decide) i
    change 6*C.tape.height i = 18 ∨ 6*C.tape.height i = 24
    omega
  · let x : Fin m := ⟨0,hm⟩
    have h (a : Fin 4) : C.tape.height (C.current 0 a x) = SwapTable.height 3 0 a :=
      Two.initial_height _ q 3 hm (by decide) (by decide) a x
    rintro (rfl|rfl)
    · exact ⟨C.current 0 1 x,congrArg (6*·) (h 1)⟩
    · exact ⟨C.current 0 0 x,congrArg (6*·) (h 0)⟩

private theorem max_test {I : Type} [Fintype I] (S : Prefix I)
    (h : S.heights = {18,24}) : S.heightBound 24 := by
  intro i
  have hi : S.height i ∈ S.heights := Prefix.mem_heights.mpr ⟨i,rfl⟩
  rw [h, mem_insert, mem_singleton] at hi
  omega

theorem max (L : ℕ) (hm : 0 < m) : (tests v W L hm).heightBound 24 :=
  max_test _ (heights v W L hm)

variable {v W}

def sixfoldLayout {I : Type} (S : Prefix I) (f : S.Layout m 14) :
    (sixfold S).Layout m 84 where
  room := f.room
  offset i := 6*f.offset i
  inside i := by
    change 6*f.offset i + 6*S.height i ≤ 84
    have := f.inside i
    omega
  apart i j hne meet same := by
    have h := f.apart i j hne meet same
    change Spacing.Separate (6*f.offset i) (6*S.height i) (6*f.offset j) (6*S.height j)
    unfold Spacing.Separate at h ⊢
    omega

theorem layout (p : Plan v W 1) (L : ℕ) (hm : 0 < m) :
    Nonempty ((tests v W L hm).Layout m 84) := by
  obtain ⟨f⟩ := Two.program_layout p L hm (by decide : 3 ≤ 3)
  exact ⟨sixfoldLayout (calendar v W L hm).tape f⟩

theorem load {I : Type} [Fintype I] (S : Prefix I) (t : ℚ) :
    (sixfold S).input.load t = 6*S.input.load t := by
  change (∑ i ∈ S.input.live t, ((6*S.height i : ℕ) : ℚ)) =
    6 * ∑ i ∈ S.input.live t, (S.height i : ℚ)
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by simp

theorem peak (hw : Lists v W) (L : ℕ) (hm : 0 < m) :
    (tests v W L hm).input.peak = ((m*84 : ℕ) : ℚ) := by
  let C := calendar v W L hm
  have hp : C.tape.input.peak = ((m*14 : ℕ) : ℚ) :=
    Two.program_peak hw L hm (by decide : 3 ≤ 3)
  have he : ((m*84 : ℕ) : ℚ) = 6*C.tape.input.peak := by rw [hp]; push_cast; ring
  rw [he]
  apply le_antisymm
  · apply Instance.peak_le
    intro t
    rw [tests, load]
    exact mul_le_mul_of_nonneg_left (C.tape.input.load_le_peak t) (by norm_num)
  · obtain ⟨t,_,ht⟩ := C.tape.peak_at_slot
    rw [ht, ← load]
    exact (sixfold C.tape).input.load_le_peak _

theorem floor (hw : Lists v W) (L : ℕ) (hm : 0 < m) (t : ℕ) (ht : t ≤ (tests v W L hm).T) :
    ((m*84 : ℕ) : ℚ) ≤ (tests v W L hm).input.load t + ((6*m : ℕ) : ℚ) := by
  rw [tests, sixfold_T, calendar] at ht
  have h : ((m*14 : ℕ) : ℚ) ≤ (calendar v W L hm).tape.input.load t + m :=
    Two.program_floor hw L hm (by decide : 3 ≤ 3) t ht
  rw [tests, load]
  push_cast at h ⊢
  linarith

theorem scaled_full {I : Type} [Fintype I] (S : Prefix I) (t : ℕ)
    (h : (∑ i ∈ S.input.live t, S.height i) = m*14) :
    (∑ i ∈ (sixfold S).input.live t, (sixfold S).height i) = m*84 := by
  change (∑ i ∈ S.input.live t, 6*S.height i) = m*84
  rw [← Finset.mul_sum,h]
  omega

theorem scaled_mass {I : Type} [Fintype I] (S : Prefix I) (f : Finset I) (t : ℕ) :
    (∑ i ∈ (sixfold S).present f t, (sixfold S).height i) =
      6 * ∑ i ∈ S.present f t, S.height i := by
  rw [Finset.mul_sum]
  rfl

theorem full (hw : Lists v W) (L : ℕ) (hm : 0 < m) (j : ℕ) (hj : j < 42*L+11) :
    let C := calendar v W L hm
    let S := tests v W L hm
    (∑ i ∈ S.input.live (C.checkpoint (2*j)), S.height i) = m*84 := by
  intro C S
  have last : C.last+1 = 84*L+21 := checkpoints v W L hm
  have h : (∑ i ∈ C.tape.input.live (C.checkpoint (2*j)), C.tape.height i) = m*14 :=
    Two.program_full hw L hm (by decide : 3 ≤ 3) (2*j) (by change 2*j ≤ C.last; omega) (by omega)
  exact scaled_full C.tape (C.checkpoint (2*j)) h

theorem reads (hq : q ≤ m) (hL : m ≤ 2^L) (hw : Lists v W) (hm : 0 < m)
    {R : Type} [Fintype R] :
    let C := calendar v W L hm
    let S := tests v W L hm
    ∀ f : R → Finset C.Job,
    (∀ i j, i ≠ j → Disjoint (f i) (f j)) →
    (∀ i t, (∑ k ∈ S.present (f i) t, S.height k) ≤ 84) →
    (∀ i j, j < 42*L+11 →
      (∑ k ∈ S.present (f i) (C.checkpoint (2*j)), S.height k) = 84) →
    Fintype.card R ≤ m ∧ ∃ M : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑M) ∧
      q - (m - Fintype.card R) ≤ M.card := by
  intro C S f sep cap all
  have last : C.last+1 = 84*L+21 := checkpoints v W L hm
  have e (i : R) (t : ℕ) : (∑ k ∈ S.present (f i) t, S.height k) =
      6 * ∑ k ∈ C.tape.present (f i) t, C.tape.height k := scaled_mass _ _ _
  refine Two.program_reads hq hL hw hm (by decide : 3 ≤ 3) f sep ?_ ?_
  · intro i t
    change (∑ k ∈ C.tape.present (f i) t, C.tape.height k) ≤ 14
    have h := cap i t
    rw [e] at h
    omega
  · intro i n hn even
    change n ≤ C.last at hn
    obtain ⟨j,rfl⟩ : ∃ j, n = 2*j := ⟨n/2, by omega⟩
    change (∑ k ∈ C.tape.present (f i) (C.checkpoint (2*j)), C.tape.height k) = 14
    have h := all i j (by omega)
    rw [e] at h
    omega

end DSA.Hardness.GridFour
