/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.TwoPhases
public import DSA.Hardness.RedWindow
public import DSA.Hardness.Expand
import Mathlib.Tactic.Choose

@[expose] public section

namespace DSA.Hardness.Spacing
open Finset Division Trimming

variable {K D a w N : ℕ}

namespace Phase
variable (p : Phase (K+D) a w) {A : Finset ℕ} {l u x : ℕ → ℕ}

theorem run_tests (inside : ∀ j, p.occ j ⊆ range (K+D))
    (full : ∀ j, (p.occ j).card = K) (inj : Set.InjOn x ↑A)
    (win : ∀ i ∈ A, p.Window (l i) (u i) (x i)) :
    ∃ (scan : Scan K D 5) (r b t : ℕ → ℕ), scan.tested = A ∧
      ∀ i ∈ A \ scan.failed a, p.Block (l i) (u i) (r i) (b i) (t i) := by
  let scan : Scan K D 5 :=
    ⟨A,l,u,fun i hi => (win i hi).top,
      fun i hi j hj hn => (win i hi).disjoint (win j hj) (fun he => hn (inj hi hj he)),
      p.occ, inside, full⟩
  have found (i : ℕ) (hi : i ∈ A \ scan.failed a) :
      ∃ r b t, p.Block (l i) (u i) r b t := by
    obtain ⟨h,hf⟩ := mem_sdiff.mp hi
    refine (win i h).block ?_
    intro j
    by_contra! hle
    exact hf (mem_filter.mpr ⟨h, j, hle⟩)
  choose! r b t h using found
  exact ⟨scan,r,b,t,rfl,h⟩

end Phase

namespace TwoPhases
variable {s : Line (K+D) (21*a)} {t : Line (K+D) (7*a)}
    (R : TwoPhases K D a s t) (d : s.Mark N)
    {fr : Finset ℕ} {r b z : ℕ → ℕ}

def redOK (fr : Finset ℕ) (r b z : ℕ → ℕ) :=
  ∀ i ∈ redTests d.kept N \ fr,
    R.red.Block (d.redLo i) (d.redHi i) (r i) (b i) (z i)

theorem neighbor_window (hN : N%2 = 1) (hr : R.redOK d fr r b z)
    (i : ℕ) (hi : i ∈ blueTests d.kept N fr) :
    R.blue.Window (z (i-1)+7*a) (r (i+1)) (d.x i) := by
  obtain ⟨hk,ho,hl,hu,hl',hu'⟩ := mem_blueTests d.limit hN hi
  have left := hr _ hl'
  have right := hr _ hu'
  have hhi : d.redHi (i-1) = d.x i := by
    rw [Line.Mark.redHi,ite_eq_right (by omega),Nat.sub_add_cancel hl]
  have hlo : d.redLo (i+1) = d.x i + 21*a := by
    rw [Line.Mark.redLo,ite_eq_right (by omega),Nat.add_sub_cancel]
  rw [hhi] at left
  rw [hlo] at right
  exact R.blue_window (d.blue i hk ho) (R.wall left (by simp)) (R.wall right (by simp))
    left.high right.low left.gaps.2.2.2 (by have := right.gaps.1; omega)

def blueOK (fr fb : Finset ℕ) (r z r' b' z' : ℕ → ℕ) :=
  ∀ i ∈ blueTests d.kept N fr \ fb,
    R.blue.Block (z (i-1)+7*a) (r (i+1)) (r' i) (b' i) (z' i)

theorem tests (hN : N%2 = 1) :
    ∃ (red blue : Scan K D 5) (r b z r' b' z' : ℕ → ℕ),
      R.redOK d (red.failed a) r b z ∧
      R.blueOK d (red.failed a) (blue.failed a) r z r' b' z' := by
  have rinj : Set.InjOn d.x ↑(redTests d.kept N) :=
    d.inj.mono (by intro i hi; exact (mem_redTests hi).1)
  obtain ⟨red,r,b,z,_,hr⟩ := R.red.run_tests R.red_inside R.red_full rinj
    (d.red_window R.red R.red_start R.red_walls hN)
  have binj : Set.InjOn d.x ↑(blueTests d.kept N (red.failed a)) :=
    d.inj.mono (by intro i hi; exact (mem_blueTests d.limit hN hi).1)
  obtain ⟨blue,r',b',z',_,hb⟩ := R.blue.run_tests R.blue_inside R.blue_full binj
    (R.neighbor_window d hN hr)
  exact ⟨red,blue,r,b,z,r',b',z',hr,hb⟩

end TwoPhases
end DSA.Hardness.Spacing
