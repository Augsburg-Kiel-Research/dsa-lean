/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeRow

@[expose] public section

/-!
# Extracting four consecutive transitions and the obstruction at a common slot
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {X : Instance ι} {y : ι → ℝ} {S A : Finset ι}
    {w v : ι → ι → ℝ} {B H : ℝ} {i j : ι}


def Tail (X : Instance ι) (y : ι → ℝ) (A S : Finset ι) : ℕ → ι → Prop
  | 0, _ => True
  | n+1, i => ∃ j k, j ∈ A ∧ k ∈ A ∧ Arc X y j k ∧
      bit S j ≠ bit S k ∧ bit S k = bit S i ∧ y k ≤ y i ∧ Tail X y A S n j

theorem Path.transitions {c : ℝ} (h : Path X y A (change S) i c) :
    ∀ n : ℕ, (n:ℝ) ≤ c → Tail X y A S n i := by
  induction h with
  | start hi =>
    intro n hn
    have hh : n = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hn)
    rw [hh,Tail]
    trivial
  | @step i j c h hj ha ih =>
    intro n hn
    cases n with
    | zero => rw [Tail]; trivial
    | succ n =>
      rw [Tail]
      by_cases he : bit S i = bit S j
      · rw [change,ite_eq_left he,add_zero] at hn
        obtain ⟨a,b,ha',hb,hab,hd,hc,hle,ht⟩ := ih (n+1) hn
        exact ⟨a,b,ha',hb,hab,hd,hc.trans he,hle.trans ha.2.le,ht⟩
      · refine ⟨i,j,h.mem,hj,ha,he,rfl,le_rfl,ih n ?_⟩
        push_cast at hn
        linarith [change_one S i j]

theorem Path.integral {c : ℝ} (h : Path X y A (change S) i c) :
    ∃ n : ℕ, c = n := by
  induction h with
  | start => exact ⟨0,by norm_num⟩
  | step _ _ _ ih =>
    obtain ⟨n,rfl⟩ := ih
    unfold change
    split
    · exact ⟨n,by ring⟩
    · exact ⟨n+1,by push_cast; ring⟩

theorem no_four (h : Single X y A S 2) {a b c d : ι}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : y a < y b) (hbc : y b < y c) (hcd : y c < y d)
    (h₁ : bit S a ≠ bit S b) (h₂ : bit S b ≠ bit S c) (h₃ : bit S c ≠ bit S d)
    {t : ℚ} (hta : X.Active a t) (htb : X.Active b t) (htc : X.Active c t)
    (htd : X.Active d t) : False := by
  have p := h t d _ (Path.step (Path.step (Path.step (Path.start (mem_filter.mpr ⟨ha,hta⟩))
      (mem_filter.mpr ⟨hb,htb⟩) ⟨X.meet_of_active hta htb,hab⟩)
      (mem_filter.mpr ⟨hc,htc⟩) ⟨X.meet_of_active htb htc,hbc⟩)
      (mem_filter.mpr ⟨hd,htd⟩) ⟨X.meet_of_active htc htd,hcd⟩)
  norm_num [change,h₁,h₂,h₃] at p

def Core (X : Instance ι) (A S : Finset ι) (x z : ℚ) (c : Bool) :=
  ∀ i ∈ A, (bit S i = c → X.Active i x) ∧ (bit S i ≠ c → X.Active i z)

def middle (x z t : ℚ) := min x z ≤ t ∧ t ≤ max x z

def stamp (x z t : ℚ) := if x ≤ z then t else -t

variable {x z t u : ℚ}

theorem internal (hi : X.Active i x) (hj : X.Active j z) (hm : X.Meet i j) :
    ∃ t, middle x z t ∧ X.Active i t ∧ X.Active j t := by
  obtain ⟨t,ht,hu⟩ := X.meet_iff.mp hm
  rcases le_total t (min x z) with h|h
  · exact ⟨min x z,⟨le_rfl,min_le_max⟩,⟨ht.1.trans h,(min_le_left _ _).trans_lt hi.2⟩,
      ⟨hu.1.trans h,(min_le_right _ _).trans_lt hj.2⟩⟩
  rcases le_total t (max x z) with hh|hh
  · exact ⟨t,⟨h,hh⟩,ht,hu⟩
  · exact ⟨max x z,⟨min_le_max,le_rfl⟩,⟨hi.1.trans (le_max_left _ _),hh.trans_lt ht.2⟩,
      ⟨hj.1.trans (le_max_right _ _),hh.trans_lt hu.2⟩⟩

theorem from_left (hi : X.Active i x) (ht : X.Active i t) (hu : middle x z u)
    (h : stamp x z u ≤ stamp x z t) : X.Active i u := by
  unfold stamp at h
  split at h
  · rename_i hx
    exact ⟨hi.1.trans ((min_eq_left hx).symm.le.trans hu.1),h.trans_lt ht.2⟩
  · rename_i hx
    exact ⟨ht.1.trans (neg_le_neg_iff.mp h),
      (hu.2.trans (max_eq_left (le_of_not_ge hx)).le).trans_lt hi.2⟩

theorem from_right (hi : X.Active i z) (ht : X.Active i t) (hu : middle x z u)
    (h : stamp x z t ≤ stamp x z u) : X.Active i u := by
  unfold stamp at h
  split at h
  · rename_i hx
    exact ⟨ht.1.trans h,(hu.2.trans (max_eq_right hx).le).trans_lt hi.2⟩
  · rename_i hx
    exact ⟨hi.1.trans ((min_eq_right (le_of_not_ge hx)).symm.le.trans hu.1),
      (neg_le_neg_iff.mp h).trans_lt ht.2⟩

end
end DSA.Batch.Change
