/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.CompileCounts
public import DSA.Hardness.Along
public import DSA.Hardness.Routing

@[expose] public section

/-!
# Load of the comparison instructions

A comparison starts and ends at the normal heights. Only one role
shrinks or grows at a time. At the comparison checkpoint the two
bit lists have the same number of ones, so they transfer exactly
the same number of units. No matching is needed for this identity.
-/

namespace DSA.Hardness.Tests
open Finset

variable {m q U : ℕ}

def mass (f : Fin 4 → Fin m → ℕ) := ∑ a, ∑ x, f a x

theorem mass_normal (m U : ℕ) : mass (m := m) (fun _ _ => U) = m*(4*U) := by
  simp [mass, Nat.mul_left_comm]

private theorem mass_mono {f g : Fin 4 → Fin m → ℕ} (h : f ≤ g) : mass f ≤ mass g :=
  sum_le_sum fun a _ => sum_le_sum fun x _ => h a x

private theorem mass_extra (f : Fin 4 → Fin m → ℕ) (r : Fin 4) (g : Bit m) :
    (∑ a, ∑ x, (f a x + if a = r then g.get x else 0)) = mass f + ∑ x, g.get x := by
  simp only [sum_add_distrib]
  apply congrArg (mass f + ·)
  rw [sum_comm]
  simp

/-- A load-preserving block starts and ends at normal heights. Each step
moves all heights in one weak direction and ends with at most m
unused units at the cap. -/
def LevelBound (U : ℕ) (l : Code m) : Prop :=
  ∀ (h : ℕ → Fin 4 → Fin m → ℕ) (n : ℕ),
    Along (fun j (s : Act m) => ∀ a x, h (j+1) a x =
      if a = s.role then s.height U x else h j a x) n l →
    h n = (fun _ _ => U) →
    h (n+l.length) = (fun _ _ => U) ∧
      ∀ j, n ≤ j → j < n+l.length →
        (h j ≤ h (j+1) ∨ h (j+1) ≤ h j) ∧ mass (h (j+1)) ≤ m*(4*U) ∧
          m*(4*U) ≤ mass (h (j+1)) + m

namespace LevelBound

theorem append {l r : Code m} (hl : LevelBound U l) (hr : LevelBound U r) :
    LevelBound U (l ++ r) := by
  intro h n instr start
  obtain ⟨il,ir⟩ := along_append.mp instr
  obtain ⟨mid,left⟩ := hl h n il start
  obtain ⟨final,right⟩ := hr h _ ir mid
  rw [List.length_append, ← Nat.add_assoc]
  refine ⟨final,?_⟩
  intro j hj hj'
  rcases lt_or_ge j (n+l.length) with hlt | hge
  · exact left j hj hlt
  · exact right j hge hj'

theorem loop (l : List ℕ) (f : ℕ → Code m) (hf : ∀ i, LevelBound U (f i)) :
    LevelBound U (l.flatMap f) := by
  induction l with
  | nil =>
    intro h n _ start
    exact ⟨start, fun j hj hj' => False.elim (not_lt_of_ge hj hj')⟩
  | cons i l ih =>
    rw [List.flatMap_cons]
    exact (hf i).append ih

theorem classes (m U : ℕ) : LevelBound U (sync m) := by
  intro h n instr start
  simp only [sync, along_cons, along_nil, and_true] at instr
  have mid : h (n+1) = fun _ _ => U := by
    funext a x
    simp [instr.1, start, Act.height]
  have final : h (n+2) = fun _ _ => U := by
    funext a x
    simp [instr.2, mid, Act.height]
  refine ⟨final,?_⟩
  intro j hj hj'
  change j < n+2 at hj'
  rcases (show j = n ∨ j = n+1 by omega) with rfl | rfl
  · rw [start, mid, mass_normal]
    exact ⟨.inl le_rfl, le_rfl, Nat.le_add_right _ _⟩
  · rw [mid, final, mass_normal]
    exact ⟨.inl le_rfl, le_rfl, Nat.le_add_right _ _⟩

theorem comparison (hu : 6 ≤ U) {a b : Fin 4} (ne : a ≠ b) {f g : Bit m}
    (balance : (∑ x, f.get x) = ∑ x, g.get x) : LevelBound U (test a b f g) := by
  intro h n instr start
  simp only [test, along_cons, along_nil, and_true] at instr
  obtain ⟨shrink,grow,undo,restore⟩ := instr
  have low (r : Fin 4) (x : Fin m) :
      h (n+1) r x = if r = b then U - g.get x else U := by
    simp [shrink, start, Act.height]
  have high (r : Fin 4) (x : Fin m) :
      h (n+2) r x = if r = a then U + f.get x else h (n+1) r x := by
    simp [grow, Act.height]
  have even : h (n+3) = h (n+1) := by
    funext r x
    by_cases hr : r = a <;> simp [undo, high, low, Act.height, hr, ne]
  have final : h (n+4) = (fun _ _ => U) := by
    funext r x
    by_cases hr : r = b <;> simp [restore, even, low, Act.height, hr]
  have down : h (n+1) ≤ h n := by
    intro r x
    rw [low, start]
    split <;> simp
  have up : h (n+1) ≤ h (n+2) := by
    intro r x
    rw [high]
    split
    · rename_i e
      rw [e, low, ite_eq_right ne]
      exact Nat.le_add_right _ _
    · exact le_rfl
  have equal : mass (h (n+2)) = m*(4*U) := by
    have e (r : Fin 4) (x : Fin m) :
        h (n+2) r x + (if r = b then g.get x else 0) =
          U + (if r = a then f.get x else 0) := by
      have := g.bound x
      rw [high, low]
      by_cases hr : r = a
      · simp [hr, ne]
      · simp only [ite_eq_right hr]
        split <;> omega
    apply Nat.add_right_cancel (m := ∑ x, g.get x)
    rw [← mass_extra _ b g, ← mass_normal m U, ← balance, ← mass_extra _ a f]
    exact sum_congr rfl fun r _ => sum_congr rfl fun x _ => e r x
  have small := (mass_mono up).trans_eq equal
  have floor : m*(4*U) ≤ mass (h (n+1)) + m := by
    have hg : (∑ x, g.get x) ≤ m := by
      have hh := sum_le_sum (s := univ) (fun x _ => g.bound x)
      simpa using hh
    refine le_trans ?_ (Nat.add_le_add_left hg _)
    rw [← mass_extra _ b g, ← mass_normal m U]
    refine sum_le_sum fun r _ => sum_le_sum fun x _ => ?_
    have := g.bound x
    change U ≤ h (n+1) r x + _
    rw [low]
    split <;> omega
  refine ⟨final,?_⟩
  intro j hj hj'
  change j < n+4 at hj'
  rcases (show j = n ∨ j = n+1 ∨ j = n+2 ∨ j = n+3 by omega) with rfl | rfl | rfl | rfl
  · exact ⟨.inr down,small,floor⟩
  · exact ⟨.inl up,equal.le,by rw [equal]; omega⟩
  · rw [even]
    exact ⟨.inr up,small,floor⟩
  · rw [even, final, mass_normal]
    rw [start] at down
    exact ⟨.inl down,le_rfl,Nat.le_add_right _ _⟩

end LevelBound

variable {v W : Fin 3 → Fin m → Fin q}

/-- Both lists of coordinate values have the same multiplicities. Apply
the bit function after grouping by coordinate value. -/
theorem report_balance (h : Lists v W) (g : Fin 3) (j : ℕ) :
    (∑ x, (report v g j).get x) = ∑ x, (report W g j).get x := by
  let f (z : Fin q) := Ranks.digit z.val j
  have regroup (w : Fin m → Fin q) :
      (∑ x, f (w x)) = ∑ z, (univ.filter (fun x => w x = z)).card * f z := by
    rw [← sum_fiberwise univ w]
    apply Fintype.sum_congr
    intro z
    apply sum_const_nat
    intro x hx
    exact congrArg f (mem_filter.mp hx).2
  change (∑ x, f (v g x)) = ∑ x, f (W g x)
  rw [regroup, regroup (W g)]
  simp only [h.counts]

theorem program_bound (h : Lists v W) (L : ℕ) (hu : 6 ≤ U) :
    LevelBound U (program v W L) := by
  have start (a b : Fin 4) (ne : a ≠ b) : LevelBound U (enter m L a b) := by
    unfold enter
    exact LevelBound.loop _ _ fun _ => LevelBound.comparison hu ne.symm rfl
  have finish (a b : Fin 4) (ne : a ≠ b) : LevelBound U (leave m L a b) := by
    unfold leave
    exact LevelBound.loop _ _ fun _ => LevelBound.comparison hu ne rfl
  have compare (g : Fin 3) (j : ℕ) : LevelBound U (both v W g j) := by
    have e := report_balance h g j
    unfold both
    apply LevelBound.append
    · exact LevelBound.comparison hu (by decide) e
    · exact LevelBound.comparison hu (by decide) e.symm
  have coord (g : Fin 3) : LevelBound U (phase v W L g) := by
    have val : LevelBound U (values v W L g) := by
      unfold values
      exact LevelBound.loop _ _ fun _ => compare g _
    exact ((start 2 3 (by decide)).append val).append (finish 2 3 (by decide))
  have sw := LevelBound.classes m U
  have a := (start 1 0 (by decide)).append (coord 0)
  have b := (a.append sw).append (coord 1)
  exact ((b.append sw).append (coord 2)).append (finish 1 0 (by decide))

end DSA.Hardness.Tests
