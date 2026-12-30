/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityTimeSuffix
public import DSA.Hardness.ArityCountGap
import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Recovering a matching-test input from a packed grid

The wall argument supplies protected chambers. Each contains a root,
so only the number of unprotected roots enters the initial loss.
-/

namespace DSA.Hardness.Arity.Scale
open Finset

variable {m q r t L : ℕ} (s : Scale m r t L) (v W : Fin 3 → Fin m → Fin q)

theorem recovery
    (step : ∀ {ι : Type} [Fintype ι] {H D : ℕ} (B : Grid.Band ι H) (a : ℕ),
      0 < a → ∀ u : Round B r a D,
        loss B (u.finals true) (u.finals false)*a ≤ 240*r*(loss B u.red u.blue*a+D)) :
    s.Recovery v W := by
  intro D y hp
  obtain ⟨U,missing,ok⟩ := Grid.isolated_sharp (P := s.tree v W) hp
  choose l k bound using fun i : ↥U => ok i.val i.property
  obtain ⟨B,h,hw,short,hit⟩ := Grid.chamber_data (P := s.tree v W) hp U l k bound
  have pos : 0 < Fintype.card (Grid.Block r) := by
    rw [Grid.block_card]
    have := s.pos
    positivity
  have size : Fintype.card ↥U ≤ Fintype.card (Grid.Block r) := by
    rw [Fintype.card_coe]
    exact card_le_univ U
  have total : 4*(2*r^2)*(420*L*r^t)+D =
      B.walls.card + Fintype.card (Grid.Block r)*(21*(40*L)*r^t)+D := by
    rw [hw,Grid.block_card,s.size_eq]
    ring
  have init (i : ↥U) : ∃ j, (y ∘ Grid.test)
      (middleParent (Grid.Block r) r s.hr t s.unit_pos (s.tests v W) j).val ∈
        Ico (B.c i).lo (B.c i).hi := ⟨i.val,hit i⟩
  obtain ⟨A,X,Y,cap,rooms,hX,cost⟩ := suffix (Grid.Block r) pos s.hr t s.unit_pos
    (s.tests v W) B size total (Grid.restrict (P := s.tree v W) hp) h s.reds.symm
    (by rw [s.size_eq]; exact short) init (step B)
  rw [Fintype.card_coe,Grid.block_card] at hX
  exact ⟨_,A,X,Y,cap,rooms,hX.trans missing,cost⟩

end DSA.Hardness.Arity.Scale
