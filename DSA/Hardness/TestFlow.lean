/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.Along
public import DSA.Hardness.CompileCounts

@[expose] public section

/-!
# Reading a comparison in a regular room

Only the checkpoint after the second change needs a load test. Its
two exceptional roles contribute opposite signed bits. After four
changes every height is normal again, even if ranks have moved.
-/

namespace DSA.Hardness.Tests.History
open Finset Ranks

variable {m q U n : ℕ} {Room : Type} {h : History m Room}
    {a b : Fin 4} {f g : Bit m}

theorem comparison (hu : 6 ≤ U) (hne : a ≠ b) (init : h.Normal U n)
    (run : Along (h.Step q U) n (test a b f g)) :
    h.Normal U (n+4) ∧
    ∀ r, f.get (h.x (n+2) a r) ≤ g.get (h.x (n+2) b r) := by
  simp only [test,along_cons] at run
  obtain ⟨one,two,three,four,_⟩ := run
  unfold Normal at *
  constructor
  · funext i x
    rw [four.ht,three.ht,two.ht,one.ht,init]
    simp only [Act.height]
    split_ifs <;> rfl
  · intro r
    let x := h.x (n+2) a r
    let y := h.x (n+2) b r
    have entry (i : Fin 4) :
        h.ht (n+2) i (h.x (n+2) i r) + (if i = b then g.get y else 0) =
          U + (if i = a then f.get x else 0) := by
      rw [two.ht,one.ht,init]
      by_cases ha : i = a
      · subst i; simp [hne,Act.height,x]
      by_cases hb : i = b
      · subst i
        have := g.bound y
        simp only [ha, ite_false, ite_true, Act.height, Nat.add_zero]
        exact Nat.sub_add_cancel (by omega : g.get y ≤ U)
      simp [ha,hb]
    have he := sum_congr (s₁ := univ) rfl (fun i _ => entry i)
    rw [sum_add_distrib,sum_add_distrib] at he
    simp only [sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul] at he
    have hl : (∑ i, h.ht (n+2) i (h.x (n+2) i r)) ≤ 4*U := two.load r
    change f.get x ≤ g.get y
    omega

theorem sync_end (init : h.Normal U n) (run : Along (h.Step q U) n (sync m)) :
    h.Normal U (n+2) := by
  simp only [sync,along_cons] at run
  unfold Normal at *
  funext i x
  rw [run.2.1.ht,run.1.ht,init]
  simp [Act.height]

/-- Propagate the initial condition, keeping the index of the
observation for each execution of the loop. -/
theorem loop {L d : ℕ} (body : ℕ → Code m) (P : ℕ → ℕ → Prop)
    (len : ∀ j, (body j).length = d)
    (step : ∀ j t, h.Normal U t → Along (h.Step q U) t (body j) →
      h.Normal U (t+d) ∧ P j t)
    (init : h.Normal U n)
    (run : Along (h.Step q U) n ((List.range L).flatMap body)) :
    h.Normal U (n+d*L) ∧ ∀ j < L, P j (n+d*j) := by
  induction L with
  | zero => simp [init]
  | succ L ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,along_append] at run
    have length : ((List.range L).flatMap body).length = d*L := by
      simp [List.length_flatMap,len,List.map_const',Nat.mul_comm]
    rw [length] at run
    have prev := ih run.1
    have last := step L _ prev.1 run.2
    rw [Nat.mul_succ,← Nat.add_assoc]
    refine ⟨last.1,fun j hj => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
    · exact last.2
    · exact prev.2 j lt

end DSA.Hardness.Tests.History
