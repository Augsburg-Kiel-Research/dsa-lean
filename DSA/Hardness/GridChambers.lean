/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.GridList
public import DSA.Hardness.GridExact
import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Total number of exact rooms in the array
-/

namespace DSA.Hardness.Grid.Band
open Finset Prefix Spacing

variable {ι J : Type} [Fintype ι] [Fintype J] {K T D H w : ℕ}

omit [Fintype ι] in
theorem terminal_cover {P : Prefix J} {y : J → ℕ} (B : Band ι H) (h : B.Safe P y)
    (hp : P.Packed y H) (hw : 0 < w) (hu : P.Uniform w) (i : ι) :
    let s := (B.c i).line (P.line hw hu hp) (h.last i hw hu hp)
    ∀ z < (B.c i).span, z ∈ s.all.biUnion (fun x => Ico x (x+w)) ∨
      z ∈ (B.c i).between (B.holes P y P.T) := by
  intro s z hz
  let c := B.c i
  by_cases hm : c.lo+z ∈ P.occupied y P.T
  · obtain ⟨j,hj,hl,hr⟩ := mem_occupied.mp hm
    have e : P.height j = w := hu ⟨j,(P.terminal_iff j).mp hj⟩
    obtain ⟨hlt,he,hin⟩ := c.translate hz (h.endpts i j) (mem_Ico.mpr ⟨hl,hr⟩)
    rw [e] at hin
    refine Or.inl (mem_biUnion.mpr ⟨_,(c.mem_line).mpr ⟨hlt,?_⟩,hin⟩)
    rw [he]
    exact P.mem_sides.mpr ⟨⟨j,(P.terminal_iff j).mp hj⟩,rfl⟩
  · have lt : c.lo+z < c.hi := by change z < c.span at hz; unfold Chamber.span at hz; omega
    exact Or.inr (c.mem.mpr ⟨hz,mem_sdiff.mpr ⟨mem_range.mpr (lt.trans_le (B.high i)),
      fun he => (mem_union.mp he).elim (B.clear i _ (mem_Ico.mpr ⟨Nat.le_add_right _ _,lt⟩)) hm⟩⟩)

theorem rooms_all {P : Prefix J} {y : J → ℕ} (B : Band ι H) (h : B.Safe P y)
    (hp : P.Packed y H) (hw : 0 < w) (hu : P.Uniform w)
    (load : P.input.load P.T = K) (total : H = B.walls.card + K + D)
    {N m : ℕ} (hn : N = 2*m-1) (c : ∀ i, ((B.c i).line (P.line hw hu hp) (h.last i hw hu hp)).Mark N) :
    ∃ A : ι → Finset ℕ,
      (∀ i, Gaps (B.c i).span w ((B.c i).between (P.side y false)) (A i) ∧
        A i ⊆ (B.c i).between (P.side y true)) ∧
      Fintype.card ι * m ≤ (∑ i, (A i).card) + (∑ i, potential (c i)) + D := by
  subst N
  choose A g sub bound using fun i => gaps_local (c i) (B.terminal_cover h hp hw hu i)
  refine ⟨A,fun i => ⟨g i,sub i⟩,?_⟩
  have v := sum_le_sum (s := univ) (fun i _ => bound i)
  rw [sum_add_distrib,sum_add_distrib,sum_const_nat (m := m) (fun _ _ => rfl),card_univ] at v
  exact v.trans (Nat.add_le_add_left ((B.sum_le _).trans_eq (h.holes_card hp load total)) _)

theorem exact_chambers (B : Band ι (K+T)) (R : Type) [Fintype R]
    (d b : ℕ) (hb : 0 < b) (hK : K = Fintype.card R*(7*b*3^d))
    (total : K+T = B.walls.card + K + D)
    (y : (Grid.build R d b hb).J → ℕ)
    (hp : (Grid.build R d b hb).P.Packed y (K+T))
    (h : B.Safe (Grid.build R d b hb).P y)
    (short : ∀ i, (B.c i).span < 2*(7*b*3^d))
    (root : ∀ i, ∃ r, y (parent R d hb r).val ∈ Ico (B.c i).lo (B.c i).hi) :
    let P := (Grid.build R d b hb).P
    ∃ A : ι → Finset ℕ,
      (∀ i, Gaps (B.c i).span (7*b) ((B.c i).between (P.side y false)) (A i) ∧
        A i ⊆ (B.c i).between (P.side y true)) ∧
      Fintype.card ι * ((3^d+1)/2) ≤ (∑ i, (A i).card) + D + (d*(120*D))/b := by
  intro P
  have pos : 0 < 7*b := by omega
  have spec := Grid.specification R d hb
  obtain ⟨c,hc⟩ := B.lists R d b hb hK total rfl y hp h spec.uniform pos short root
  have odd : 3^d%2 = 1 := by rw [Nat.pow_mod]; simp
  have half : ∀ n : ℕ, n%2 = 1 → n = 2*((n+1)/2)-1 := by intro n hn; omega
  have load : P.input.load P.T = K := by rw [hK]; exact spec.full _ le_rfl
  have sz : (∑ i, potential (c i)) ≤ (d*(120*D))/b := (Nat.le_div_iff_mul_le hb).mpr hc
  obtain ⟨A,g,hs⟩ := B.rooms_all h hp pos spec.uniform load total
    (m := (3^d+1)/2) (N := 3^d) (half _ odd) c
  exact ⟨A,g,by omega⟩

end DSA.Hardness.Grid.Band
