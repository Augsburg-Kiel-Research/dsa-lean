/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireFill
public import DSA.Hardness.SplitTestColor
public import DSA.Hardness.Embed

@[expose] public section

namespace DSA.Hardness.Wire
open Finset

/-!
## A placement for the expanded suffix

Colors label unit cells in the available rooms. The color of a
piece depends on its position in the printed list, even if its
fields coincide with those of another piece.
-/

variable {J : Type} {P : Prefix J} {s : List Job} {m w R : ℕ}

theorem Prints.live_bound [Fintype J] (h : Prints (job P) s)
    (peak : P.input.peak ≤ R) (t : ℕ) :
    (s.filter (fun j => decide (j.1 ≤ t ∧ t < j.2.1))).length ≤ R := by
  let q := fun i => P.input.Active i t
  have hp := h.select (fun j => decide (j.1 ≤ t ∧ t < j.2.1)) q (by
    intro i
    simp [q,Instance.Active,Prefix.input,job]
    exact decide_eq_true_iff)
  classical
  rw [hp.length_eq,Fintype.card_subtype]
  exact P.input.card_live_le (fun i => by
    rw [P.integral]
    exact_mod_cast P.pos i) peak t

def positioned (s : List Job) (f : ℕ → ℕ) :=
  (List.range s.length).map fun i => (s.getD i (0,0,0), f i)

theorem positioned_fst (s : List Job) (f : ℕ → ℕ) :
    (positioned s f).map Prod.fst = s := by
  apply List.ext_getElem
  · simp [positioned]
  · intro i _ h
    simp [positioned,List.getD_eq_getElem?_getD,h]

theorem prints_positioned (e : Fin s.length ≃ J) (he : ∀ i, s.get i = job P (e i))
    {y : J → ℕ} {f : ℕ → ℕ} (hy : ∀ i : Fin s.length, y (e i) = f i.val) :
    Prints (fun j => (job P j,y j)) (positioned s f) := by
  refine ((Prints.range s.length).map (fun i => (s.getD i (0,0,0), f i))).equiv e ?_
  intro i
  simp only [hy]
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.isLt,Option.getD_some]
  exact Prod.ext (he i) rfl

theorem unit_layout (h : Prints (job P) s) (hw : 0 < w)
    (unit : ∀ i, P.height i = 1) {f : ℕ → ℕ}
    (bound : ∀ i : Fin s.length, f i.val < m*w)
    (diff : ∀ i j : Fin s.length, i ≠ j →
      (s.get i).1 < (s.get j).2.1 → (s.get j).1 < (s.get i).2.1 → f i.val ≠ f j.val) :
    ∃ lay : P.Layout m w, Prints (fun i => (job P i,lay.bottom i))
      (positioned s (fun i => 2*(f i/w)*w+f i%w)) := by
  obtain ⟨e,he⟩ := h.index
  let c (i : J) := f (e.symm i).val
  have b (i : J) : c i < m*w := bound _
  have ok (i j : J) (ne : i ≠ j) (meet : P.input.Meet i j) : c i ≠ c j := by
    apply diff _ _ (e.symm.injective.ne ne)
    all_goals
      rw [he,he,e.apply_symm_apply,e.apply_symm_apply]
      simp only [Instance.Meet,Prefix.input,Nat.cast_lt] at meet
    · exact meet.1
    · exact meet.2
  let lay : P.Layout m w := {
    room := fun i => ⟨c i / w,(Nat.div_lt_iff_lt_mul hw).mpr (b i)⟩
    offset := fun i => c i % w
    inside := by intro i; rw [unit]; exact Nat.mod_lt _ hw
    apart := by
      intro i j ne meet same
      have div : c i / w = c j / w := congrArg Fin.val same
      have mod : c i % w ≠ c j % w := by
        intro heq
        apply ok i j ne meet
        calc
          c i = c i % w + w * (c i / w) := (Nat.mod_add_div _ _).symm
          _ = c j := by rw [div, heq, Nat.mod_add_div]
      unfold Spacing.Separate
      rw [unit,unit]
      omega }
  refine ⟨lay,prints_positioned e he ?_⟩
  intro i
  simp [Prefix.Layout.bottom,lay,c]

end DSA.Hardness.Wire
