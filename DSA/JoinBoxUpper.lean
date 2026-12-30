/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinBoxUpperBounds

@[expose] public section

/-!
# Sharp upper order for pointwise boxing at every fixed capacity

This is the matching upper bound in Theorem boxlow. At peak K, every
slot has excess at most D, where D² ≤ C(b)² K ⌊log₂(2K)⌋. We count the
whole hull of each box, including any gaps in its occupation.
-/

namespace DSA.Box.Fine.Fixed
open Three (order_ge_two)

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {b K : ℕ} {xs : List ι}

theorem pointwise (hb : 0 < b) (hn : xs.Nodup)
    (hk : ∀ t, units (active X t) xs ≤ K) (t : ℚ) :
    committed X b t (unit X b (Three.accuracy K.log2) xs) ≤
      units (active X t) xs + allowance b K := by
  let s := Three.accuracy K.log2
  have hs : 0 < s := lt_of_lt_of_le (by decide : 0 < 2) (order_ge_two _)
  have hh := unit_spec X hb hs hn
  rcases Nat.eq_zero_or_pos K with he|hp
  · have hnil : xs = [] := by
      by_contra hn
      obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ hn
      have hv : 0 < units (active X (X.start i)) xs :=
        units_pos.mpr ⟨i,hi,decide_eq_true (X.active_start i)⟩
      exact (hv.trans_le (hk _)).ne he.symm
    have hu : unit X b s xs = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro ys hy
      obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (hh.room _ hy).1
      have := hh.perm.mem_iff.mp (List.mem_flatten.mpr ⟨ys,hy,hi⟩)
      simp [hnil] at this
    dsimp only [s] at hu
    simp [hu,committed]
  have hc : s * committed X b t (unit X b s xs) ≤
      s * units (active X t) xs + constant b*K := by
    apply (hh.load t).trans
    rw [add_mul,add_assoc]
    exact Nat.add_le_add le_rfl ((Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (hk t)) _).trans (cost hb hp))
  rw [← Nat.sub_le_iff_le_add',allowance,Nat.le_div_iff_mul_le hs]
  rw [mul_comm,Nat.mul_sub]
  exact Nat.sub_le_iff_le_add'.mpr hc

variable [Fintype ι]

theorem load_eq (hu : ∀ i, X.height i = 1) (hn : xs.Nodup)
    (hc : ∀ i, i ∈ xs) (t : ℚ) : X.load t = ↑(units (active X t) xs) := by
  have he : X.live t = (xs.filter (active X t)).toFinset := by
    ext i
    simp [hc,active]
  simp only [Instance.load,hu,he,Finset.sum_const,List.toFinset_card_of_nodup (hn.filter _),
    units,nsmul_eq_mul,mul_one]

/-- Every input label appears exactly once, with a fixed feasible row
inside its box. The peak and load in the conclusion refer to the original
instance, including when its label type is empty. -/
theorem pointwise_upper (hb : 2 ≤ b) (hu : ∀ i, X.height i = 1) (hn : xs.Nodup)
    (hc : ∀ i, i ∈ xs) :
    let K := ⌊X.peak⌋₊
    let D := allowance b K
    let boxes := unit X b (Three.accuracy K.log2) xs
    X.peak = K ∧ boxes.flatten.Perm xs ∧
    (∀ ys ∈ boxes, (batchInstance X ys).Feasible b) ∧
    (∀ t, (committed X b t boxes:ℚ) ≤ X.load t + D) ∧
    D^2 ≤ constant b^2 * K * (2*K).log2 := by
  let K := ⌊X.peak⌋₊
  have hl (t) := load_eq hu hn hc t
  have hk (t) : units (active X t) xs ≤ K :=
    Nat.le_floor ((hl t).symm.le.trans (X.load_le_peak t))
  have hs : 0 < Three.accuracy K.log2 := lt_of_lt_of_le (by decide : 0 < 2) (order_ge_two _)
  have hh := unit_spec X (show 0 < b by omega) hs hn
  refine ⟨le_antisymm (X.peak_le fun t => (hl t).le.trans (Nat.cast_le.mpr (hk t)))
    (Nat.floor_le X.peak_nonneg),hh.perm,?_,?_,squared b K⟩
  · intro ys hy
    exact (hh.room ys hy).fits ((List.sublist_flatten_of_mem hy).nodup
      (hh.perm.nodup_iff.mpr hn)) (fun i _ => (hu i).le)
  · intro t
    rw [hl]
    exact_mod_cast pointwise (b := b) (by omega) hn hk t

end DSA.Box.Fine.Fixed
