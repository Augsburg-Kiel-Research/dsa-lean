/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityTimeExtract
public import DSA.Hardness.ArityCountLoss
public import DSA.Hardness.Blue

@[expose] public section

/-!
# Iterating a one-round estimate on an arbitrary packing

The potential may count only the starts in the protected chambers.
The balance used at each step concerns all starts, including those
outside the chambers. Its constant difference is the number of roots.
-/

namespace DSA.Hardness.Arity
open Finset

variable {ι J : Type} [Fintype ι] [Fintype J] (R : Type) [Fintype R]
  {r t b D H : ℕ}

theorem Spec.balance {U : Prefix.Built} (s : Spec R r t b U)
    (hb : 0 < b) {y : U.J → ℕ} (hp : U.P.Packed y H) :
    (U.P.side y true).card = (U.P.side y false).card + Fintype.card R := by
  have pos : 0 < 21*b := by omega
  let L := U.P.line pos s.uniform hp
  have e : (U.P.side y true).card + (U.P.side y false).card = Fintype.card R*r^t := by
    change L.red.card + L.blue.card = _
    rw [← card_union_of_disjoint L.colors,← s.terminals]
    exact U.P.line_card pos s.uniform hp
  have f : (U.P.side y true).card = (Grid.reds U.P).card := U.P.side_count hp true
  have := s.red
  omega

theorem round_step (hr : 7 ≤ r ∧ r%2=1) (t : ℕ) (hb : 0 < b)
    (B : Grid.Band ι H) (size : Fintype.card ι ≤ Fintype.card R)
    (total : H = B.walls.card + Fintype.card R*(21*b*r^(t+1)) + D)
    {U : Prefix.Built} (s : Spec R r t (r*b) U)
    {y : Next U.P r → ℕ} (hp : (extend U.P r hb).Packed y H)
    (hs : B.Safe (extend U.P r hb) y)
    (loss : Finset ℕ → Finset ℕ → ℕ)
    (step : ∀ a, 0 < a → ∀ u : Round B r a D,
      loss (u.finals true) (u.finals false)*a ≤ 240*r*(loss u.red u.blue*a+D)) :
    loss ((extend U.P r hb).side y true) ((extend U.P r hb).side y false)*b ≤
      240*r*(loss (starts U.P y true) (starts U.P y false)*b+D) := by
  have bal : (starts U.P y false).card + Fintype.card ι ≤ (starts U.P y true).card := by
    unfold starts
    rw [Spec.balance R s (Nat.mul_pos (by omega) hb) (restrict_packed U.P hp)]
    exact Nat.add_le_add_left size _
  obtain ⟨u,red,blue,finals⟩ :=
    read_round U.P hr hp hs s.uniform (grow_spec R hr U hb s).full total bal
  have h := step b hb u
  rw [red, blue, finals, finals] at h
  exact h

theorem iterate (hr : 7 ≤ r ∧ r%2=1) (t : ℕ) (hb : 0 < b)
    (B : Grid.Band ι H) (size : Fintype.card ι ≤ Fintype.card R)
    (total : H = B.walls.card + Fintype.card R*(21*b*r^t) + D)
    {y : (build R r hr t b hb).J → ℕ} (hp : (build R r hr t b hb).P.Packed y H)
    (hs : B.Safe (build R r hr t b hb).P y)
    (loss : Finset ℕ → Finset ℕ → ℕ)
    (step : ∀ a, 0 < a → ∀ u : Round B r a D,
      loss (u.finals true) (u.finals false)*a ≤ 240*r*(loss u.red u.blue*a+D)) :
    Cost r t b D (loss (univ.image (fun i => y (parent R r hr t hb i).val)) ∅)
      (loss ((build R r hr t b hb).P.side y true) ((build R r hr t b hb).P.side y false)) := by
  induction t generalizing b with
  | zero =>
    have red : (build R r hr 0 b hb).P.side y true =
        univ.image (fun i => y (parent R r hr 0 hb i).val) := by
      ext z
      rw [Prefix.mem_side,mem_image]
      constructor
      · rintro ⟨j,_,e⟩
        exact ⟨j.val,mem_univ _,e⟩
      · rintro ⟨i,_,e⟩
        exact ⟨⟨i,rfl⟩,rfl,e⟩
    have blue : (build R r hr 0 b hb).P.side y false = ∅ := by
      ext z
      rw [Prefix.mem_side]
      exact iff_of_false (fun ⟨_,h,_⟩ => Bool.noConfusion (show true = false from h))
        (notMem_empty _)
    rw [red,blue]
    exact Cost.zero _ _ _ _
  | succ t ih =>
    have pos : 0 < r*b := Nat.mul_pos (by omega) hb
    let U := build R r hr t (r*b) pos
    have total' : H = B.walls.card + Fintype.card R*(21*(r*b)*r^t) + D := by
      apply total.trans
      rw [pow_succ]
      ring
    have prior := ih pos total' (restrict_packed U.P (ha := hb) hp)
      (restrict_safe U.P (ha := hb) hs)
    exact prior.succ (round_step R hr t hb B size total (specification R r hr t pos)
      hp hs loss step)

end DSA.Hardness.Arity
