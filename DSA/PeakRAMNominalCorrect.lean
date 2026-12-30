/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMNominalRows

@[expose] public section

namespace DSA.RAM.Peak.Nominal
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

open Restore Reduction

variable {n d b w B : ℕ} [Nonempty (Fin n)] {X : Instance (Fin n)}
    {γ : Type} [Fintype γ] {Y : Instance γ} {l : Layout X d Y}

theorem boxed (hc : Compressed X d Y) (hd : 0 < d) (f : Fractions l) (e : γ ≃ Fin b)
    (w : ℕ) (k : Fin (size X d b)) (hk : k.val < b) :
    let F := table hd f e w
    F.left k = F.boxL ⟨k.val,hk⟩ ∧ F.right k = F.boxR ⟨k.val,hk⟩ ∧ F.height k = F.boxHeight := by
  let L := ids X hd e
  let j := e.symm ⟨k.val,hk⟩
  have he : L.symm k = .inr j := by
    apply L.injective
    rw [L.apply_symm_apply]
    apply Fin.ext
    rw [ids_val,raw,show e j = ⟨k.val,hk⟩ from e.apply_symm_apply _]
  change ⌊(objects _ _ Y).start (L.symm k)⌋₊ = ⌊Y.start j⌋₊ ∧
    ⌊(objects _ _ Y).stop (L.symm k)⌋₊ = ⌊Y.stop j⌋₊ ∧
    integerHeight (Restore.degree d) ((objects _ _ Y).height (L.symm k)) = boxHeight d
  rw [he]
  refine ⟨rfl,rfl,?_⟩
  exact congrArg (integerHeight _) (hc.height j)

theorem survivor (hd : 0 < d) (f : Fractions l) (e : γ ≃ Fin b)
    (w : ℕ) (k : Fin (size X d b)) (hk : b ≤ k.val) :
    let F := table hd f e w
    ∃ i : Fin n, F.h i ≠ 0 ∧ k.val = F.next i.val ∧
      F.left k = F.l i ∧ F.right k = F.r i ∧ F.height k = F.h i := by
  let L := ids X hd e
  have ht := L.apply_symm_apply k
  rcases he : L.symm k with i|j
  · rw [he] at ht
    have hh := (nonzero X hd i.val).mpr i.property
    refine ⟨i.val,hh,congrArg Fin.val ht.symm,?_⟩
    change ⌊(objects _ _ Y).start (L.symm k)⌋₊ = Near.left X i.val ∧
      ⌊(objects _ _ Y).stop (L.symm k)⌋₊ = Near.right X i.val ∧
      integerHeight (Restore.degree d) ((objects _ _ Y).height (L.symm k)) = observed X d i.val
    rw [he]
    exact ⟨Nat.floor_natCast _,Nat.floor_natCast _,(observed_eq X hd i.val hh).symm⟩
  rw [he] at ht
  have hh : (e j).val = k.val := congrArg Fin.val ht
  exact (hk.not_gt (hh ▸ (e j).isLt)).elim

theorem correct (hc : Compressed X d Y) (hd : 0 < d) (f : Fractions l)
    (e : γ ≃ Fin b) (hw : 0 < w) : (table hd f e w).Correct := by
  refine ⟨hw,rfl,count_le hd hc e,fun i => ((packet hd l e).owner i).isLt,?_,
    boxed hc hd f e w,survivor hd f e w,?_⟩
  · intro i hi
    have hx : i ∉ Restore.selected X d := fun h => hi ((zero X hd i).mpr h)
    refine ⟨owner_individual hd l e i hi,?_,?_⟩
    · change f.upper i = _
      rw [Fractions.upper,dite_eq_right hx]
    change f.lower i = _
    rw [Fractions.lower,dite_eq_right hx]
  intro k
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := rows hd l e hc k
  change ⌊(packet hd l e).Z.start k⌋₊ < 2*n ∧ ⌊(packet hd l e).Z.stop k⌋₊ < 2*n
  rw [hi,hj,Nat.floor_natCast,Nat.floor_natCast]
  exact ⟨((Near.left_lt_right X i i).mpr (X.valid i)).trans (Near.right_lt X i),Near.right_lt X j⟩

theorem room (hc : Compressed X d Y) (hd : 0 < d) (f : Fractions l)
    (e : γ ≃ Fin b) (hw : 0 < w) (hn : 2*n+1 ≤ B)
    (hb : integerBound (Restore.degree d) ≤ B)
    (hf : ∀ i, f.num i ≤ B ∧ f.den i ≤ B) : (table hd f e w).Room B := by
  refine ⟨correct hc hd f e hw,hn,?_,?_⟩
  · intro k
    let A := packet hd l e
    have hh : ∀ i, Parameters.tiny (Restore.degree d) ≤ A.Z.height i :=
      fun i => Reduction.minimum hc (Restore.large hd) ((ids X hd e).symm i)
    have hv : A.Z.peak ≤ 1 + 6*Parameters.tau (Restore.degree d) :=
      (relabel_peak _ _).trans (Reduction.peak hc (normalized_peak _).le)
    let G := grid (Restore.degree d) (Restore.large hd)
    have hk : ⌈(G.rounded A.Z).peak⌉₊ ≤ B := (peak_bound (Restore.large hd) hh hv).trans hb
    have hi := ((G.rounded A.Z).height_le_peak k).trans (Nat.ceil_le.mp hk)
    exact (Nat.cast_le (α := ℚ)).mp hi
  intro i
  change f.upper i ≤ _ ∧ f.lower i ≤ _
  unfold Fractions.upper Fractions.lower
  split
  · exact hf _
  omega

end DSA.RAM.Peak.Nominal
