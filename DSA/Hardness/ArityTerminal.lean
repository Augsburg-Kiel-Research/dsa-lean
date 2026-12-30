/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityCount
public import DSA.Hardness.ArityTerminalWindow
public import DSA.Hardness.GridCollect
public import DSA.Hardness.GridChambers
import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Exact test rooms at the end of the odd-arity rounds

Singleton runs of excessive width each use a distinct vacant cell.
Summing only over retained chambers costs at most D, even when some
terminal jobs lie outside the retained chambers.
-/

namespace DSA.Hardness.Arity
open Finset Prefix Spacing Grid

variable {H w D m : ℕ}

theorem terminal_gaps (s : Line H w) {v : Finset ℕ}
    (cover : ∀ z < H, z ∈ s.all.biUnion (fun x => Ico x (x+w)) ∨ z ∈ v) :
    ∃ A : Finset ℕ, Gaps H w s.blue A ∧ A ⊆ s.red ∧
      2*score s.red s.blue ≤ s.red.card + A.card + v.card := by
  have top (x : ℕ) (hx : x ∈ s.red) := s.top x (mem_union_left _ hx)
  have sep (x : ℕ) (hx : x ∈ s.red) (y : ℕ) (hy : y ∈ s.blue) :
      Separate x w y w := by
    refine s.apart x (mem_union_left _ hx) y (mem_union_right _ hy) ?_
    rintro rfl
    exact disjoint_left.mp s.colors hx hy
  let W := windows H w w s.red s.blue s.pos s.pos top sep
  have cov (z : ℕ) (hz : z < H) : z ∈ s.red.biUnion (fun x => Ico x (x+w)) ∨
      z ∈ s.blue.biUnion (fun y => Ico y (y+w)) ∨ z ∈ v := by
    rcases cover _ hz with h | h
    · obtain ⟨x,hx,hz⟩ := mem_biUnion.mp h
      rcases mem_union.mp hx with hx | hx
      · exact Or.inl (mem_biUnion.mpr ⟨_,hx,hz⟩)
      · exact Or.inr (Or.inl (mem_biUnion.mpr ⟨_,hx,hz⟩))
    · exact Or.inr (Or.inr h)
  let A := (solo s.red s.blue).filter (fun x => W.hi x - W.lo x = w)
  have exact_end (x) (hx : x ∈ A) :
      x ∈ solo s.red s.blue ∧ W.lo x = x ∧ W.hi x = x+w := by
    obtain ⟨hs,he⟩ := mem_filter.mp hx
    have := W.inside x hs
    exact ⟨hs,by omega⟩
  have sub : A ⊆ s.red := fun x hx => (mem_solo.mp (exact_end x hx).1).1
  refine ⟨A,⟨fun x hx => top x (sub hx),?_,?_,?_,?_⟩,sub,?_⟩
  · intro x hx
    obtain ⟨hs,e,_⟩ := exact_end x hx
    simpa only [e] using W.left x hs
  · intro x hx
    obtain ⟨hs,_,e⟩ := exact_end x hx
    simpa only [e] using W.right x hs
  · intro x hx y hy
    exact Or.symm (sep x (sub hx) y hy)
  · intro x hx y hy hne
    exact s.apart x (mem_union_left _ (sub hx)) y (mem_union_left _ (sub hy)) hne
  · have cost : (solo s.red s.blue).card ≤ A.card + v.card := by
      have e := filter_loss (a := 1) (solo s.red s.blue)
        (fun x => W.hi x - W.lo x = w) (fun x => (Ico (W.lo x) (W.hi x) ∩ v).card)
        (W.charge v (fun _ h => h)) (by
          intro x hx fail
          have := W.inside x hx
          have := W.width x hx v top sep cov
          omega)
      simpa only [Nat.mul_one] using e
    have := solo_count s.red s.blue
    omega

variable {ι J I : Type} [Fintype ι] [Fintype J] [Fintype I]
  {B : Band ι H} {P : Prefix J} {S : Prefix I} {z : J ⊕ I → ℕ}

private theorem terminal_load {y : J → ℕ} (hp : P.Packed y H)
    (hu : P.Uniform w) (hw : 0 < w) :
    P.input.load P.T = ((Fintype.card P.Last*w : ℕ) : ℚ) := by
  have last (j) (hj : j ∈ P.input.live P.T) : P.stop j = P.T + 1 :=
    (P.terminal_iff _).mp ((P.active_iff _ _).mp (P.input.mem_live.mp hj))
  have card : (P.input.live P.T).card = Fintype.card P.Last := by
    rw [← P.line_card hw hu hp,← P.line_image hw hu hp]
    symm
    apply card_image_of_injOn
    intro i hi j hj e
    have eq : (⟨i,last i hi⟩ : P.Last) = ⟨j,last j hj⟩ := P.last_injective hp e
    exact congrArg Subtype.val eq
  have eq : P.input.load P.T = ∑ _ ∈ P.input.live P.T, (w : ℚ) := by
    refine sum_congr rfl ?_
    intro j hj
    rw [P.integral j,hu ⟨j,last j hj⟩]
  rw [eq,sum_const,nsmul_eq_mul,card,Nat.cast_mul]

theorem terminal_capacity (hp : (P.splice S).Packed z H) (safe : B.Safe (P.splice S) z)
    (hu : P.Uniform w) (hw : 0 < w) (hm : m = (reds P).card)
    (total : H = B.walls.card + Fintype.card P.Last*w + D) :
    ∃ A : Finset ℕ, Capacity S (fun j => z (.inr j)) A m D w ∧
      2*(∑ i, score ((B.c i).between (P.side (fun j => z (.inl j)) true))
        ((B.c i).between (P.side (fun j => z (.inl j)) false))) ≤ m + A.card + D := by
  let y (j : J) := z (.inl j)
  have hl : P.Packed y H := ((P.splice_packed_iff S hu).mp hp).1
  have h : B.Safe P y :=
    ⟨fun i j => safe.endpts i (.inl j),fun j => safe.free (.inl j)⟩
  let R (i) := (B.c i).between (P.side y true)
  let U (i) := (B.c i).between (P.side y false)
  let v (i) := (B.c i).between (B.holes P y P.T)
  have local_bound (i : ι) :
      ∃ A : Finset ℕ, Gaps (B.c i).span w (U i) A ∧ A ⊆ R i ∧
        2*score (R i) (U i) ≤ (R i).card + A.card + (v i).card :=
    terminal_gaps ((B.c i).line (P.line hw hu hl) (h.last i hw hu hl))
      (B.terminal_cover h hl hw hu i)
  choose A g sub bound using local_bound
  obtain ⟨A',he,hc⟩ := Band.collect hp safe hu hw hm total A (fun i => ⟨g i,sub i⟩)
  have count : (∑ i, (R i).card) ≤ m :=
    (B.sum_le _).trans_eq ((P.side_count hl true).trans hm.symm)
  have holes : (∑ i, (v i).card) ≤ D :=
    (B.sum_le _).trans_eq (h.holes_card hl (terminal_load hl hu hw) total)
  refine ⟨A',hc,?_⟩
  rw [he,mul_sum]
  have est := sum_le_sum (s := univ) (fun i _ => bound i)
  rw [sum_add_distrib,sum_add_distrib] at est
  exact est.trans (Nat.add_le_add (Nat.add_le_add_right count _) holes)

end DSA.Hardness.Arity
