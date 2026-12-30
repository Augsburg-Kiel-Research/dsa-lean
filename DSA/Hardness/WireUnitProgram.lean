/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireColor
public import DSA.Hardness.WireUnitPosition
public import DSA.Hardness.WireFrontAdviceRoom
public import DSA.Hardness.WirePiecesTime
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace DSA.Hardness.Wire
open Turing.MultiTapeTM ComputableInPolyTime


def assign (m w : ℕ) (s : List Job) :=
  positioned s (fun i => roomAddress w ((colors (m*w) s).getD i 0))

theorem assign_fst (m w : ℕ) (s : List Job) :
    (assign m w s).map Prod.fst = s := positioned_fst _ _

theorem assign_correct {J : Type} [Fintype J] {P : Prefix J} {s : List Job} {m w : ℕ}
    (h : Prints (job P) s) (hw : 0 < w) (unit : ∀ i, P.height i = 1)
    (peak : P.input.peak ≤ ((m*w : ℕ) : ℚ)) :
    ∃ lay : P.Layout m w, Prints (fun i => (job P i,lay.bottom i)) (assign m w s) := by
  obtain ⟨le,away⟩ := colors_correct h.proper (h.live_bound peak)
  exact unit_layout (f := fun i => (colors (m*w) s).getD i 0) h hw unit le away

private theorem poly_positioned {α : Type} {e : α ↪ List Bool} {w : α → ℕ}
    {s : α → List Job} {c : α → List ℕ}
    (hw : ComputableInPolyTime w e encUnary)
    (hs : ComputableInPolyTime s e (encList encJob))
    (hc : ComputableInPolyTime c e (encList encUnary)) :
    ComputableInPolyTime (fun x =>
      positioned (s x) (fun i => roomAddress (w x) ((c x).getD i 0))) e
      (encList (encProd encJob encUnary)) := by
  polytime [positioned]

@[fun_prop]
theorem poly_assign {α : Type} {e : α ↪ List Bool} {m w : α → ℕ} {s : α → List Job}
    (hm : ComputableInPolyTime m e encUnary) (hw : ComputableInPolyTime w e encUnary)
    (hs : ComputableInPolyTime s e (encList encJob)) :
    ComputableInPolyTime (fun x => assign (m x) (w x) (s x)) e
      (encList (encProd encJob encUnary)) := by
  have hc := poly_colors.comp ((unary_mul' hm hw).prod hs)
  simp only [Function.comp_def] at hc
  exact poly_positioned hw hs hc

end DSA.Hardness.Wire
