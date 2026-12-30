/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinSplit
public import DSA.Integer

@[expose] public section

/-!
# Raising the odd heights before alternating row selection

Orient intersecting requests by increasing address. The shift of a
vertex counts the largest number of increments strictly before it on
a path. The path may pass through any unmarked vertex as well.
-/

namespace DSA.Join.Rows
open Finset
open scoped Classical

variable {α : Type}

structure Layout (X : Instance α) (d z : α → ℕ) (H : ℕ) : Prop where
  pos : ∀ i, 0 < d i
  top : ∀ i, z i + d i ≤ H
  sep : ∀ i j, i ≠ j → X.Meet i j → z i+d i ≤ z j ∨ z j+d j ≤ z i

inductive Path (X : Instance α) (d z a : α → ℕ) : α → ℕ → Prop
  | start (i) : Path X d z a i 0
  | append {i j k} (h : Path X d z a i k) (hm : X.Meet i j)
      (hz : z i + d i ≤ z j) : Path X d z a j (k + a i)

noncomputable def shift (X : Instance α) (d z a : α → ℕ) (i : α) : ℕ :=
  Nat.findGreatest (Path X d z a i) (z i)

noncomputable def excess [Fintype α] (X : Instance α) (d z a : α → ℕ) :=
  univ.sup (fun i => shift X d z a i + a i)

variable {X : Instance α} {d z a : α → ℕ} {u k H : ℕ} {i j : α}

theorem Path.cost (h : Path X d z a i k) (ha : ∀ i, a i*u ≤ d i) :
    k*u ≤ z i := by
  induction h with
  | start i => simp
  | append h hm hz ih =>
    rw [add_mul]
    exact (Nat.add_le_add ih (ha _)).trans hz

theorem reached (X : Instance α) (d z a : α → ℕ) (i : α) :
    Path X d z a i (shift X d z a i) :=
  Nat.findGreatest_spec (P := Path X d z a i) (Nat.zero_le _) (.start _)

theorem Path.le_shift (h : Path X d z a i k) (ha : ∀ i, a i ≤ d i) :
    k ≤ shift X d z a i := by
  have hh := h.cost (u := 1) (by simpa using ha)
  exact Nat.le_findGreatest (P := Path X d z a i) (by simpa using hh) h

theorem shift_sep (ha : ∀ i, a i ≤ d i) (hm : X.Meet i j) (hz : z i+d i ≤ z j) :
    z i+shift X d z a i+(d i+a i) ≤ z j+shift X d z a j := by
  have hh := ((reached X d z a i).append hm hz).le_shift ha
  omega

variable [Fintype α]

theorem path_le_excess (h : Path X d z a i k) (ha : ∀ i, a i ≤ d i) :
    k + a i ≤ excess X d z a :=
  (Nat.add_le_add_right (h.le_shift ha) _).trans
    (le_sup (f := fun i => shift X d z a i + a i) (mem_univ i))

theorem Layout.increase (h : Layout X d z H) (ha : ∀ i, a i ≤ d i) :
    Layout X (d+a) (z+shift X d z a) (H+excess X d z a) := by
  refine ⟨fun i => Nat.add_pos_left (h.pos i) _,fun i => ?_,fun i j he hm => ?_⟩
  · have hb := h.top i
    have hc := path_le_excess (reached X d z a i) ha
    simp only [Pi.add_apply]
    omega
  · exact (h.sep i j he hm).imp (shift_sep ha hm) (shift_sep ha (X.meet_symm hm))

theorem Layout.excess_bound (h : Layout X d z H) (ha : ∀ i, a i*u ≤ d i) :
    excess X d z a * u ≤ H := by
  by_cases hu : u = 0
  · simp [hu]
  apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hu)).mp
  apply Finset.sup_le
  intro i _
  apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hu)).mpr
  rw [add_mul]
  exact (Nat.add_le_add ((reached X d z a i).cost ha) (ha _)).trans (h.top i)

theorem floor_layout {y : α → ℝ} {K : ℝ} (hd : X.Integral d) (hy : X.Fits y K) :
    Layout X d (fun i => ⌊y i⌋₊) ⌊K⌋₊ := by
  have hh := hd.floor hy (univ.toList)
  refine ⟨fun i => ?_,fun i => hh.1 i (by simp),fun i j => hh.2 i (by simp) j (by simp)⟩
  have hp := X.pos i
  rw [hd i] at hp
  exact_mod_cast hp

end DSA.Join.Rows
