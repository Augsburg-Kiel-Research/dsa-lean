/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.PrefixLoss
import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Charging by chamber

A single chamber can have different loads at different snapshots.
We charge each failed interval to vacancies at the snapshot where it
failed. The global bound is applied only after summing over chambers.
-/

namespace DSA.Hardness.Grid
open Finset Spacing Trimming
open Spacing.Division

variable {H w a N : ℕ}

def Covered (p : Phase H a w) (v : Fin 5 → Finset ℕ) : Prop :=
  ∀ j, range H \ v j ⊆ busy p.rows a j ∪ p.walls.biUnion (fun x => Ico x (x+w))

def cost (v : Fin 5 → Finset ℕ) := ∑ j, (v j).card

theorem charge (p : Phase H a w) {A : Finset ℕ} {l u x : ℕ → ℕ}
    {v : Fin 5 → Finset ℕ} (cover : Covered p v) (inj : Set.InjOn x ↑A)
    (win : ∀ i ∈ A, p.Window (l i) (u i) (x i)) :
    ∃ (F : Finset ℕ) (r b t : ℕ → ℕ), F.card * a ≤ cost v ∧
      ∀ i ∈ A \ F, p.Block (l i) (u i) (r i) (b i) (t i) := by
  let q : Phase H a w := {p with occ := fun j => range H \ v j, cover := cover}
  let cells (i : ℕ) (j : Fin 5) := Ico (l i) (u i) ∩ v j
  let F := A.filter (fun i => ∃ j, a ≤ (cells i j).card)
  have bound (j : Fin 5) : ∑ i ∈ A, (cells i j).card ≤ (v j).card := by
    have ds : (↑A : Set ℕ).PairwiseDisjoint (fun i => cells i j) := by
      intro i hi k hk ne
      refine disjoint_left.mpr ?_
      intro y hy hz
      have := mem_Ico.mp (mem_inter.mp hy).1
      have := mem_Ico.mp (mem_inter.mp hz).1
      have := (win i hi).disjoint (win k hk) (fun h => ne (inj hi hk h))
      omega
    rw [← card_biUnion ds]
    exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)
  have hc : F.card*a ≤ cost v := by
    calc
      _ = ∑ _i ∈ F, a := (sum_const_nat (fun _ _ => rfl)).symm
      _ ≤ ∑ i ∈ F, ∑ j, (cells i j).card := by
        apply sum_le_sum
        intro i hi
        obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
        exact hj.trans (single_le_sum (f := fun t => (cells i t).card)
          (fun _ _ => Nat.zero_le _) (mem_univ j))
      _ ≤ ∑ i ∈ A, ∑ j, (cells i j).card :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ cost v := by rw [sum_comm]; exact sum_le_sum (fun j _ => bound j)
  have pick (i : ℕ) (hi : i ∈ A \ F) : ∃ r b t, p.Block (l i) (u i) r b t := by
    obtain ⟨hit,hf⟩ := mem_sdiff.mp hi
    have g := win i hit
    have g' : q.Window (l i) (u i) (x i) :=
      ⟨g.top,g.left,g.right,g.clear,g.single⟩
    have h (j : Fin 5) : (Ico (l i) (u i) \ q.occ j).card < a := by
      have sub : Ico (l i) (u i) \ q.occ j ⊆ cells i j := by
        intro c hc
        obtain ⟨hl,hn⟩ := mem_sdiff.mp hc
        exact mem_inter.mpr ⟨hl,by
          by_contra ht
          exact hn (mem_sdiff.mpr ⟨mem_range.mpr ((mem_Ico.mp hl).2.trans_le g.top),ht⟩)⟩
      exact lt_of_not_ge (fun e => hf (mem_filter.mpr ⟨hit,j,e.trans (card_le_card sub)⟩))
    obtain ⟨r,b,t,s⟩ := g'.block h
    exact ⟨r,b,t,s.low,s.high,s.width,s.order₁,s.order₂,s.left,s.middle,s.right⟩
  choose! r b t ht using pick
  exact ⟨F,r,b,t,hc,ht⟩

theorem advance {K D : ℕ} {s : Line (K+D) (21*a)} {t : Line (K+D) (7*a)}
    (R : TwoPhases K D a s t) (d : s.Mark N) (hN : N%2 = 1)
    {v u : Fin 5 → Finset ℕ} (rv : Covered R.red v) (bu : Covered R.blue u) :
    ∃ d' : t.Mark (3*N),
      Prefix.potential d' * a ≤ Prefix.potential d * (3*a) + 15*cost v + 9*cost u := by
  have ri : Set.InjOn d.x ↑(redTests d.kept N) :=
    d.inj.mono (by intro i hi; exact (mem_redTests hi).1)
  obtain ⟨fr,r,b,z,rc,hr⟩ := charge R.red rv ri
    (d.red_window R.red R.red_start R.red_walls hN)
  have bi : Set.InjOn d.x ↑(blueTests d.kept N fr) :=
    d.inj.mono (by intro i hi; exact (mem_blueTests d.limit hN hi).1)
  obtain ⟨fb,r',b',z',bc,hb⟩ := charge R.blue bu bi (R.neighbor_window d hN hr)
  obtain ⟨d',hd⟩ := (R.retain d hN hr hb).expand
  refine ⟨d',?_⟩
  have hl : protectLeft {0} = {0} := by simp [protectLeft]
  have hu : protectRight {N-1} = {3*N-1} := by
    simp only [protectRight,image_singleton]
    congr 1
    omega
  have step := expand_step N d.kept {0} {N-1} fr fb
  rw [hl,hu] at step
  have val : Prefix.potential d' ≤ 3*Prefix.potential d + 15*fr.card + 9*fb.card := by
    unfold Prefix.potential
    rw [hd]
    obtain ⟨h,h'⟩ := step
    omega
  refine (Nat.mul_le_mul_right a val).trans ?_
  rw [add_mul,add_mul,mul_assoc 15,mul_assoc 9,
    mul_comm 3 (Prefix.potential d), mul_assoc]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 15 rc) _)
    (Nat.mul_le_mul_left 9 bc)

end DSA.Hardness.Grid
