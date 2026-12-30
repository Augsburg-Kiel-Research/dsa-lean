/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ThreeGapsGeometry
public import DSA.Hardness.TwoRead
public import DSA.Hardness.TwoCompilePeak

@[expose] public section

/-!
# Reading the three-height array between permanent walls

First retain gaps that are full at all nine even initialization rows.
The initial tall inventory ensures that many of these have width 22.
Scan these rooms at the remaining even checkpoints and read the matching
from their actual jobs.
-/

namespace DSA.Hardness.Three
open Finset

variable {m q D L e : ℕ} {A B : Finset ℕ} {w : ℕ → ℕ}

theorem inventory (C : Calendar m) (f : ℕ → Finset C.Job)
    (sep : ∀ p ∈ A, ∀ r ∈ A, p ≠ r → Disjoint (f p) (f r)) (a : Fin 4) :
    (∑ p ∈ A, C.count (f p) 0 a) ≤ m := by
  have hd : (↑A : Set ℕ).PairwiseDisjoint (fun p => C.ranks (f p) 0 a) := by
    intro p hp r hr ne
    refine disjoint_left.mpr ?_
    intro x hx hy
    exact disjoint_left.mp (sep p hp r hr ne) (C.mem_ranks.mp hx) (C.mem_ranks.mp hy)
  have := card_le_univ (A.biUnion (fun p => C.ranks (f p) 0 a))
  rw [card_biUnion hd,Fintype.card_fin] at this
  exact this

/-- The scan hypothesis concerns live jobs at actual times. The request
counts at row zero follow from current ranks and the replacement rule. -/
theorem gap_counts (G : List (Two.Gate m)) (q : ℕ) (hm : 0 < m)
    {z : ℕ} (hw : z ≤ 22) :
    let C := Two.compile (Two.steps G) q 5 hm (by decide)
    ∀ f : Finset C.Job,
    (∀ t, (∑ i ∈ C.tape.present f t, C.tape.height i) ≤ z) →
    (∀ j, j < 9 → (∑ i ∈ C.tape.present f (C.checkpoint (2*j)), C.tape.height i) = z) →
    let s := C.count f 0 1 + C.count f 0 3
    let t := C.count f 0 0 + C.count f 0 2
    5*s+6*t = z ∧ s ≤ t ∧ (z = 0 ∨ z = 22 ∨ s+1 ≤ t) := by
  intro C f cap full s t
  have eq (n : ℕ) (hn : n < 17) :=
    C.present_height f n (by rw [Two.compile_last]; omega) (SwapTable.height 5 n)
      (Two.initial_height (Two.steps G) q 5 hm (by decide) hn)
  have filled (j : ℕ) (hj : j < 9) :
      (∑ a, C.count f (2*j) a * SwapTable.height 5 (2*j) a) = z :=
    (eq (2*j) (by omega)).symm.trans (full j hj)
  have bound (n : ℕ) (hn : n < 17) :
      (∑ a, C.count f n a * SwapTable.height 5 n a) ≤ z :=
    (eq n hn).symm.le.trans (cap (C.checkpoint n))
  have stay (n : ℕ) (hn : n < 16) (a : Fin 4) (ha : SwapTable.replace (n+1) a = false) :
      C.count f (n+1) a = C.count f n a := by
    apply Calendar.count_stay
    simp [C,Two.compile,show n+1 < 17 by omega,ha]
  refine ⟨?_,(SwapTable.gap hw (C.count f) filled bound stay).2⟩
  have first := filled 0 (by decide)
  rw [Fin.sum_univ_four] at first
  change C.count f 0 0 * 6 + C.count f 0 1 * 5 + C.count f 0 2 * 6 + C.count f 0 3 * 5 = z at first
  unfold s t
  omega

theorem wide (G : List (Two.Gate m)) (q : ℕ) (hm : 0 < m)
    (cover : 22*(m-e) ≤ ∑ p ∈ A, w p) (narrow : ∀ p ∈ A, w p ≤ 22) :
    let C := Two.compile (Two.steps G) q 5 hm (by decide)
    ∀ f : ℕ → Finset C.Job,
    (∀ p ∈ A, ∀ r ∈ A, p ≠ r → Disjoint (f p) (f r)) →
    (∀ p ∈ A, ∀ t, (∑ i ∈ C.tape.present (f p) t, C.tape.height i) ≤ w p) →
    (∀ p ∈ A, ∀ j, j < 9 →
      (∑ i ∈ C.tape.present (f p) (C.checkpoint (2*j)), C.tape.height i) = w p) →
    5*(m - (A.filter (fun p => w p = 22)).card) ≤ 22*e := by
  intro C f sep cap full
  let s (p) := C.count (f p) 0 1 + C.count (f p) 0 3
  let t (p) := C.count (f p) 0 0 + C.count (f p) 0 2
  refine room_bound (s := s) (t := t) cover ?_ ?_
  · unfold t
    rw [sum_add_distrib, two_mul]
    exact Nat.add_le_add (inventory C f sep 0) (inventory C f sep 2)
  · intro p hp
    have result := gap_counts G q hm (narrow p hp) (f p) (cap p hp) (full p hp)
    exact ⟨result.1, narrow p hp, result.2.2⟩

variable {v W : Fin 3 → Fin m → Fin q}

def tests (v W : Fin 3 → Fin m → Fin q) (L : ℕ) (hm : 0 < m) :=
  Two.compile (Two.steps (Two.program v W L)) q 5 hm (by decide)

/-- The hypotheses on the array provide only the wall and gap geometry
and a packing of the compiled tape. Fullness is derived by scanning. -/
theorem matching (hq : q ≤ m) (hL : m ≤ 2^L) (hw : Lists v W) (hm : 0 < m)
    {y : (tests v W L hm).Job → ℕ} (u : Strip (tests v W L hm).tape m D B y)
    (g : Narrow B A w) (cover : 22*(m-e) ≤ ∑ p ∈ A, w p) :
    ∃ M : Finset (Fin m), (∀ i, Set.InjOn (v i) ↑M) ∧
      5*(q-M.card) ≤ 22*(e+9*D) + 5*((42*L+2)*D) := by
  let C := tests v W L hm
  let f := residents y w
  have last : C.last + 1 = 84*L+21 := Two.program_checkpoints v W L 5 hm (by decide)
  have full (j : ℕ) (hj : j < 42*L+11) :
      (∑ i ∈ C.tape.input.live (C.checkpoint (2*j)), C.tape.height i) = m*22 :=
    Two.program_full hw L hm (by decide : 3 ≤ 5) (2*j) (by change 2*j ≤ C.last; omega) (by omega)
  obtain ⟨T,sub,loss,init⟩ := u.select g (k := 9) (fun j => C.checkpoint (2*j))
    (fun j hj => full j (by omega))
  let R := T.filter (fun p => w p = 22)
  have gt := g.restrict sub
  have enough : 5*(m-R.card) ≤ 22*(e+9*D) :=
    wide (Two.program v W L) q hm (width_after cover g.width sub loss) gt.width f
      (fun _ hp _ hr ne => gt.separate y hp hr ne) (u.capacity gt) init
  have gr : Narrow B R w := gt.restrict (filter_subset _ _)
  obtain ⟨P,pr,drop,rest⟩ := u.select gr (k := 42*L+2)
    (fun j => C.checkpoint (2*(j+9))) (fun j hj => full (j+9) (by omega))
  have sep (i j : ↥P) (ne : i ≠ j) : Disjoint (f i.val) (f j.val) :=
    gr.separate y (pr i.property) (pr j.property) (fun he => ne (Subtype.ext he))
  have cap (i : ↥P) (t : ℕ) : (∑ k ∈ C.tape.present (f i.val) t, C.tape.height k) ≤ 22 :=
    (u.capacity gr _ (pr i.property) t).trans_eq (mem_filter.mp (pr i.property)).2
  have all (i : ↥P) (n : ℕ) (hn : n ≤ C.last) (even : n % 2 = 0) :
      (∑ k ∈ C.tape.present (f i.val) (C.checkpoint n), C.tape.height k) = 22 := by
    obtain ⟨hi,eq⟩ := mem_filter.mp (pr i.property)
    obtain ⟨j,rfl⟩ : ∃ j, n = 2*j := ⟨n/2, by omega⟩
    by_cases hj : j < 9
    · exact (init _ hi j hj).trans eq
    · have he := rest i.val i.property (j-9) (by omega)
      rw [Nat.sub_add_cancel (by omega : 9 ≤ j)] at he
      exact he.trans eq
  obtain ⟨_,M,inj,size⟩ := Two.program_reads hq hL hw hm (by decide : 3 ≤ 5)
    (fun i : ↥P => f i.val) sep cap all
  rw [Fintype.card_coe] at size
  exact ⟨M,inj,by omega⟩

variable {u F b r : ℕ}

/-- The looser geometric estimate allows the nine initialization scans
also to have been charged when classifying bad blocks. -/
theorem array_matching (hq : q ≤ m) (hw : Lists v W) (hm : 0 < m)
    (hu : 1 ≤ u) (rows : m = 2*u^2) (bits : L = Nat.clog 2 m)
    {y : (tests v W L hm).Job → ℕ} (strip : Strip (tests v W L hm).tape m D B y)
    (g : Narrow B A w) (cover : 22*(m-(b+r)) ≤ ∑ p ∈ A, w p)
    (walls : F ≤ 4*u*D+32) (bad : b ≤ 6*F+10*D+32) (runs : r ≤ b+D+1) :
    ∃ M : Finset (Fin m), (∀ i, Set.InjOn (v i) ↑M) ∧ q ≤ M.card + 430*u*D + 1976 := by
  have hL : m ≤ 2^L := by rw [bits]; exact Nat.le_pow_clog (by decide) _
  have small : L ≤ 2*u := by rw [bits]; have := bit_bound hu rows; omega
  obtain ⟨M,inj,loss⟩ := matching hq hL hw hm strip g cover
  have := array_bound hu small walls bad runs loss
  exact ⟨M,inj,by omega⟩

/-- Scanning the nine initial checkpoints separately means that the
array estimate needs to account for vacancies only at the final row. -/
theorem array_matching_sharp (hq : q ≤ m) (hw : Lists v W) (hm : 0 < m)
    (hu : 4 ≤ u) (rows : m = 2*u^2) (bits : L = Nat.clog 2 m)
    {y : (tests v W L hm).Job → ℕ} (strip : Strip (tests v W L hm).tape m D B y)
    (g : Narrow B A w) (cover : 22*(m-(b+r)) ≤ ∑ p ∈ A, w p)
    (walls : F ≤ 4*u*D+32) (bad : b ≤ 6*F+D+32) (runs : r ≤ b+D+1) :
    ∃ M : Finset (Fin m), (∀ i, Set.InjOn (v i) ↑M) ∧ q ≤ M.card + 299*u*D + 1976 := by
  have hL : m ≤ 2^L := by rw [bits]; exact Nat.le_pow_clog (by decide) _
  have small : L ≤ 2*u-1 := by rw [bits]; exact bit_bound (by omega) rows
  obtain ⟨M,inj,loss⟩ := matching hq hL hw hm strip g cover
  have := array_bound_sharp hu small walls bad runs loss
  exact ⟨M,inj,by omega⟩

end DSA.Hardness.Three
