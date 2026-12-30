/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityTimeIterate
public import DSA.Hardness.ArityPotential
public import DSA.Hardness.ArityTerminal
public import DSA.Hardness.SixRead

@[expose] public section

/-!
# From lost red runs to test-room capacities

At positive depth the blue class is nonempty, and the factor of two
in the terminal potential pays for the loss of singleton runs. At
depth zero the protected root is itself the candidate test room.
-/

namespace DSA.Hardness.Arity
open Finset

variable {ι R I : Type} [Fintype ι] [Fintype R] [Fintype I] {H r t b m D : ℕ}

theorem root_loss (B : Grid.Band ι H) (x : R → ℕ)
    (hit : ∀ i, ∃ j, x j ∈ Ico (B.c i).lo (B.c i).hi) :
    loss B (univ.image x) ∅ ≤ Fintype.card R - Fintype.card ι := by
  have count : (univ.image x).card ≤ Fintype.card R := card_image_le.trans_eq card_univ
  have enough : Fintype.card ι ≤ totalScore B (univ.image x) ∅ := by
    rw [totalScore_eq]
    calc
      _ = ∑ _ : ι, 1 := by simp
      _ ≤ _ := by
        refine sum_le_sum ?_
        intro i _
        obtain ⟨j,hj⟩ := hit i
        exact card_pos.mpr ⟨_,mem_image_of_mem _
          (mem_inter.mpr ⟨hj,mem_image_of_mem x (mem_univ j)⟩)⟩
  rw [loss,ite_eq_left rfl]
  omega

private theorem blue_present {U : Prefix.Built} (s : Spec R r t b U)
    (hr : 7 ≤ r ∧ r%2=1) (ht : 0 < t) (hb : 0 < b) (hR : 0 < Fintype.card R)
    {y : U.J → ℕ} (hp : U.P.Packed y H) :
    U.P.side y false ≠ ∅ := by
  have mul : Fintype.card R < Fintype.card R * r^t := by
    have h : 1 < r^t := Nat.one_lt_pow (by omega) (by omega)
    exact (Nat.mul_one _).symm.trans_lt (Nat.mul_lt_mul_of_pos_left h hR)
  have red := s.red
  have eq : (U.P.side y true).card = (Grid.reds U.P).card := U.P.side_count hp true
  have bal := Spec.balance R s hb hp
  intro h
  rw [h,card_empty] at bal
  omega

theorem suffix (R : Type) [Fintype R] (hR : 0 < Fintype.card R)
    (hr : 7 ≤ r ∧ r%2=1) (t : ℕ) (hb : 0 < b) (S : Prefix I)
    (B : Grid.Band ι H) (size : Fintype.card ι ≤ Fintype.card R)
    (total : H = B.walls.card + Fintype.card R*(21*b*r^t) + D)
    {z : (build R r hr t b hb).J ⊕ I → ℕ}
    (hp : (middle R r hr t b hb S).Packed z H)
    (safe : B.Safe (middle R r hr t b hb S) z)
    (hm : m = (Grid.reds (build R r hr t b hb).P).card)
    (short : ∀ i, (B.c i).span < 2*(21*b*r^t))
    (root : ∀ i, ∃ j, z (middleParent R r hr t hb S j).val ∈ Ico (B.c i).lo (B.c i).hi)
    (step : ∀ a, 0 < a → ∀ u : Round B r a D,
      loss B (u.finals true) (u.finals false)*a ≤ 240*r*(loss B u.red u.blue*a+D)) :
    ∃ A X Y, Grid.Capacity S (fun j => z (.inr j)) A m D (21*b) ∧
      m ≤ A.card + D + Y ∧ X ≤ Fintype.card R - Fintype.card ι ∧ Cost r t b D X Y := by
  have hw : 0 < 21*b := by omega
  by_cases ht : t = 0
  · subst t
    have eq : m = Fintype.card R := hm.trans (Grid.plain_red R hw)
    simp only [pow_zero,mul_one] at total short
    obtain ⟨A,cap,hA⟩ := Grid.Band.plain_suffix (R := R) (S := S) (hw := hw)
      hp safe eq total short root
    exact ⟨A,Fintype.card R - Fintype.card ι,Fintype.card R - Fintype.card ι,cap,by omega,le_rfl,Cost.zero _ _ _ _⟩
  let P := (build R r hr t b hb).P
  let y (j) := z (.inl j)
  have s := specification R r hr t hb
  have hl : P.Packed y H := ((P.splice_packed_iff S s.uniform).mp hp).1
  have hs : B.Safe P y :=
    ⟨fun i j => safe.endpts i (.inl j),fun j => safe.free (.inl j)⟩
  have cost := iterate R hr t hb B size total hl hs (loss B) step
  have init := root_loss B (fun i => y (parent R r hr t hb i).val) root
  have tot : H = B.walls.card + Fintype.card P.Last*(21*b) + D := by
    have e : Fintype.card P.Last = Fintype.card R*r^t := s.terminals
    rw [e]
    exact total.trans (by ring)
  obtain ⟨A,cap,hA⟩ := terminal_capacity (P := P) (S := S) hp safe s.uniform hw hm tot
  refine ⟨A,_,_,cap,?_,init,cost⟩
  have blue := blue_present s hr (by omega) hb hR hl
  have eq : (P.side y true).card = m := (P.side_count hl true).trans hm.symm
  change 2 * totalScore B (P.side y true) (P.side y false) ≤ m + A.card + D at hA
  change m ≤ A.card + D + loss B (P.side y true) (P.side y false)
  rw [loss,ite_eq_right blue,eq]
  omega

end DSA.Hardness.Arity
