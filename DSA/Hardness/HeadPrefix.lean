/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.HeadRead
public import DSA.Hardness.HeadFixed
public import DSA.Hardness.HeadPlace
public import DSA.Hardness.HeadBoundary

@[expose] public section

/-!
# The initial alternating list as an instance of storage allocation

The time windows are fixed before any placement is known. Disjointness
in the storage instance implies the local conditions at each merge.
We link consecutive local orders using the live jobs at their shared slot.
-/

namespace DSA.Hardness.Head.Timed
open Finset Spacing
open Spacing.Division (Kind live size)
open Spacing.Division.Kind

variable {h a D : ℕ} {y : Id h → ℕ} {ha : 0 < a}

/-- The exact peak is already attained at the first slot. -/
theorem exact_peak (h : ℕ) (ha : 0 < a) : (input h ha).peak = (peak h a : ℚ) := by
  refine le_antisymm (peak_upper h ha) (le_trans ?_ ((input h ha).load_le_peak (0 : ℕ)))
  rw [Instance.load, live_eq, start_set, ← initial_load h a, Nat.cast_sum]
  exact le_rfl

private theorem batch_load (i : Fin h) (z : Fin 5) (a : ℕ) :
    ∑ j ∈ (live z).image (job i), height a j = 3*(7*a) := by
  have inj : Function.Injective (job i) := by
    intro k l he
    simpa [job] using he
  rw [sum_image inj.injOn]
  change ∑ k ∈ live z, size k * a = 3*(7*a)
  rw [← sum_mul]
  have hs : ∀ t, ∑ k ∈ live t, size k = 21 := by decide
  rw [hs]
  omega

/-- All five snapshots are full, including those with temporary jobs. -/
theorem full (h : ℕ) (ha : 0 < a) (t : ℕ) (ht : t ≤ 5*h) :
    (input h ha).load t = (peak h a : ℚ) := by
  refine le_antisymm (((input h ha).load_le_peak _).trans (peak_upper h ha)) ?_
  rw [Instance.load,live_eq]
  have hcast : ∑ j ∈ atTime h t, (input h ha).height j =
      ((∑ j ∈ atTime h t, height a j : ℕ) : ℚ) := by rw [Nat.cast_sum]; rfl
  rw [hcast,Nat.cast_le]
  by_cases h0 : t = 0
  · rw [h0,start_set,initial_load]
  let i : Fin h := ⟨(t-1)/5,by omega⟩
  let z : Fin 5 := ⟨(t-1)%5,by omega⟩
  have he : t = 5*i.val+1+z.val := by dsimp [i,z]; omega
  have hd : Disjoint ((live z).image (job i)) (fixed i) := by
    refine disjoint_left.mpr ?_
    intro j hj
    obtain ⟨k,_,rfl⟩ := mem_image.mp hj
    exact job_not_mem i k
  have hs : (live z).image (job i) ∪ fixed i ⊆ atTime h t := by
    intro j hj
    apply mem_atTime.mpr
    rcases mem_union.mp hj with h₁ | h₂
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp h₁
      rw [he]
      exact job_active i k z hk
    · exact fixed_active i j h₂ _ (by omega) (by omega)
  have heq : ∑ j ∈ (live z).image (job i) ∪ fixed i, height a j = peak h a := by
    rw [sum_union hd, batch_load, fixed_load]
  rw [← heq]
  exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)

namespace Placed
variable (hy : Placed h a D y) (ha : 0 < a) (i : Fin h)

def keep : Merge.Fixed (Id h) (peak h a) D (7*a) where
  jobs := fixed i
  pos := y
  height := height a
  positive j _ := Nat.mul_pos (sizes j).1 ha
  bound j _ := hy.1 j
  apart j hj k hk hn :=
    hy.2 (5*i.val) j (mem_atTime.mpr (fixed_active i j hj _ le_rfl (by omega)))
      k (mem_atTime.mpr (fixed_active i k hk _ le_rfl (by omega))) hn
  load := fixed_load i a

private theorem beside {j : Id h} {t : ℕ} (hj : j ∉ fixed i)
    (ht : j ∈ atTime h t) (hl : 5*i.val ≤ t) (hu : t ≤ 5*(i.val+1)) :
    (hy.keep ha i).Fits (y j) (height a j) := by
  refine ⟨hy.1 j, fun k hk => ?_⟩
  exact hy.2 t j ht k (mem_atTime.mpr (fixed_active i k hk t hl hu))
    (fun e => hj (e.symm ▸ (show k ∈ fixed i from hk)))

private theorem starting :
    current i ∈ atTime h (5*i.val) ∧ due i ∈ atTime h (5*i.val) := by
  rw [before]
  exact ⟨mem_insert_self _ _,mem_insert_of_mem (mem_insert_self _ _)⟩

noncomputable def round : Round (peak h a) D a (Id h) where
  fixed := hy.keep ha i
  label := label y (fixed i)
  x := y (current i)
  y := y (due i)
  pos k := y (job i k)
  head := by
    have e := hy.beside ha i (current_not_mem i) (starting i).1 le_rfl (by omega)
    rw [height,(current_size i).1] at e
    exact e
  waiting := by
    have e := hy.beside ha i (due_not_mem i) (starting i).2 le_rfl (by omega)
    rw [show 2*(7*a) = 14*a by omega]
    exact e
  disjoint := by
    have e := hy.2 _ _ (starting i).1 _ (starting i).2 (current_ne i)
    rw [height,(current_size i).1] at e
    rw [show 2*(7*a) = 14*a by omega]
    exact e
  fit k := by
    have e : job i k ∈ atTime h (start (job i k)) :=
      mem_atTime.mpr ⟨le_rfl,(times _).1⟩
    have hb : birth k ≤ 5 := by cases k <;> decide
    exact hy.beside ha i (job_not_mem i k) e (by simp [job,start])
      (by simp only [job,start]; omega)
  apart z k hk k' hk' hne := by
    have hn : job i k ≠ job i k' := by simp [job,hne]
    exact hy.2 _ _ (mem_atTime.mpr (job_active i k z hk)) _
      (mem_atTime.mpr (job_active i k' z hk')) hn

private theorem restricted {A : Finset (Id h)} {j : Id h}
    (hi : Set.InjOn y ↑(Insert.insert j A : Finset (Id h))) : Set.InjOn y ↑A :=
  hi.mono (by intro k hk; exact mem_insert_of_mem (show k ∈ A from hk))

theorem before_round : read y (atTime h (5*i.val)) = (hy.round ha i).before := by
  have inj := hy.inj ha (5*i.val)
  rw [before] at inj ⊢
  have sub := restricted inj
  have val := restricted sub
  have h₀ : ∀ j ∈ fixed i, label y (fixed i) (y j) = tag j := fun _ h => label_at val h
  have h₁ := insert_label sub (f := label y (fixed i)) h₀
  have h₂ := insert_label inj
    (f := fun p => if p = y (due i) then tag (due i) else label y (fixed i) p) h₁
  rw [read_eq inj (fun p => if p = y (current i) then tag (current i)
    else if p = y (due i) then tag (due i) else label y (fixed i) p) h₂,
    image_insert, image_insert, (current_size i).2]
  rfl

theorem after_round : read y (atTime h (5*(i.val+1))) = (hy.round ha i).after := by
  have inj := hy.inj ha (5*(i.val+1))
  rw [after] at inj ⊢
  have sub₁ := restricted inj
  have sub₂ := restricted sub₁
  have val := restricted sub₂
  let f₁ (p : ℕ) := if p = y (job i last) then Job.blue else label y (fixed i) p
  let f₂ (p : ℕ) := if p = y (job i second) then Job.head else f₁ p
  have h₀ : ∀ j ∈ fixed i, label y (fixed i) (y j) = tag j := fun _ h => label_at val h
  have h₁ := insert_label sub₂ (f := label y (fixed i)) h₀
  have h₂ := insert_label sub₁ (f := f₁) h₁
  have h₃ := insert_label inj (f := f₂) h₂
  rw [read_eq inj (fun p => if p = y (job i first) then Job.red else f₂ p) h₃,
    image_insert, image_insert, image_insert]
  rfl

include hy ha in
theorem execute :
    Execution (peak h a) D a h (read y (atTime h 0)) (read y (atTime h (5*h))) := by
  have rest (n j : ℕ) (e : j+n = h) :
      Execution (peak h a) D a n (read y (atTime h (5*j))) (read y (atTime h (5*h))) := by
    induction n generalizing j with
    | zero =>
      rw [show j = h by omega]
      exact .empty _
    | succ n ih =>
      let k : Fin h := ⟨j,by omega⟩
      have tail := ih (j+1) (by omega)
      rw [show read y (atTime h (5*j)) = (hy.round ha k).before from hy.before_round ha k]
      refine .next (hy.round ha k) ?_
      rw [← hy.after_round ha k]
      exact tail
  exact rest h 0 (by omega)

end Placed

/-- All integral packings with excess strictly less than a have
the same final color order, even when individual orientations differ. -/
theorem alternating_order
    (hy : (input h ha).Fits (fun j => (y j : ℝ)) ((peak h a+D : ℕ) : ℝ)) (small : D < a) :
    (read y (atTime h (5*h))).map finish = alternating h := by
  have hp := placed hy
  have h0 := hp.inj ha 0
  have hx : (read y (atTime h 0)).Perm (initial h) := by
    rw [start_set] at h0 ⊢
    exact read_initial h0
  exact ((hp.execute (ha := ha)).order small hx).1

/-- All surviving jobs have the same height, including the last head. -/
theorem end_size (j : Id h) (hj : j ∈ atTime h (5*h)) : units j = 7 := by
  rw [mem_atTime,Active] at hj
  rcases j with u | i | ⟨i,k⟩
  · rfl
  · simp only [stop] at hj; omega
  · cases k <;> first | rfl | (simp only [stop, death] at hj; omega)

/-- Flooring preserves the strict order of the live jobs. In the last
slot the resulting ordered word is alternating. This covers all real
packings below the threshold, with no restriction on the grid. -/
theorem real_order {H : ℝ} {x : Id h → ℝ} (hx : (input h ha).Fits x H)
    (small : H < ((peak h a+a : ℕ) : ℝ)) :
    let y := fun j => ⌊x j⌋₊
    (∀ t, ∀ j ∈ atTime h t, ∀ k ∈ atTime h t, x j < x k ↔ y j < y k) ∧
    (read y (atTime h (5*h))).map finish = alternating h := by
  intro y
  have hp := hx.peak_le
  rw [exact_peak, Rat.cast_natCast] at hp
  have hlo : peak h a ≤ ⌊H⌋₊ := Nat.le_floor hp
  have hhi : ⌊H⌋₊ < peak h a+a :=
    Nat.cast_lt.mp ((Nat.floor_le hx.nonneg).trans_lt small)
  let d := ⌊H⌋₊ - peak h a
  have fit : (input h ha).Fits (fun j => (y j : ℝ)) ((peak h a+d : ℕ) : ℝ) := by
    rw [show peak h a+d = ⌊H⌋₊ by unfold d; omega]
    exact (integral h ha).fits (ids := univ.toList) (by simp) ((integral h ha).floor hx _)
  refine ⟨?_, alternating_order fit (by unfold d; omega)⟩
  intro t j hj k hk
  constructor
  · intro hn
    have ne : y j ≠ y k := fun he => hn.ne (congrArg x ((placed fit).inj ha t hj hk he))
    exact lt_of_le_of_ne (Nat.floor_mono hn.le) ne
  · intro hn
    exact lt_of_not_ge (fun hge => hn.not_ge (Nat.floor_mono hge))

end DSA.Hardness.Head.Timed
