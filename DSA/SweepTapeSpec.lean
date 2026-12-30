/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepTapeRun

@[expose] public section

/-!
# Meaning of tape records

An option is a private reservation or a shared cell. Every feasible
partial assignment passes exactly the checks performed on its tape
representation. Filtering a witness at an arrival recovers the active
records of the mathematical sweep.
-/

namespace DSA.Machine.SweepTape

open DSA.Sweep (Layout)

variable {n m : ℕ} (X : Instance (Fin n)) (G : Layout (Fin n) m) (cap : ℕ)

def item (i : Fin n) : Item := (i.val, X.start i, X.stop i, X.height i)

def dest : Option (Fin m) → ℕ
  | none => 0
  | some d => d.val + 1

def entry (i : Fin n) (c : ℕ) : Entry :=
  (item X i, c, decide (c ≤ cap ∧ G.Legal X i c),
    (G.span i c).lo, (G.span i c).hi, dest (G.choice i c).dest)

def limit (d : Fin m) : Bound := (d.val+1,G.budget d)

def bounds := (List.finRange m).map (limit G)

def witness (is : List (Fin n)) (x : Fin n → ℕ) : Witness :=
  is.map fun i => entry X G cap i (x i)

theorem meet_iff (i j : Fin n) :
    meet (item X i) (item X j) = true ↔ Sweep.touches X.Meet i j := by
  simp only [meet,item,Bool.and_eq_true]
  exact ⟨Or.inl,fun h => h.elim id X.meet_symm⟩

theorem alive_iff (i : Fin n) (c : ℕ) (t : ℚ) :
    alive t (entry X G cap i c) = true ↔ X.Active i t := by
  simp [alive,entry,item,Instance.Active]

theorem same_dest (d e : Option (Fin m)) :
    dest d ≠ 0 ∧ dest d = dest e ↔ ∃ k, d = some k ∧ e = some k := by
  cases d <;> cases e <;> simp [dest,Fin.val_inj,eq_comm]

theorem fits_iff (i j : Fin n) (c b : ℕ) :
    fits (entry X G cap i c) (entry X G cap j b) = true ↔
      (i ≠ j → G.Compatible i c j b) := by
  simp [fits,entry,item,same_dest,Fin.val_inj,Layout.Compatible]
  tauto

theorem charge_eq (d : Fin m) (i : Fin n) (c : ℕ) :
    charge (limit G d) (entry X G cap i c) = (G.rules X).usage i c d := by
  simp only [charge,limit,entry,item,Layout.rules]
  have he (q : Option (Fin m)) : dest q = d.val+1 ↔ q = some d := by
    cases q <;> simp [dest,Fin.val_inj]
  simp only [he]

theorem enough_iff (is : List (Fin n)) (x : Fin n → ℕ) (d : Fin m) :
    enough (witness X G cap is x) (limit G d) = true ↔
    (is.map fun i => (G.rules X).usage i (x i) d).sum ≤ G.budget d := by
  simp only [enough,decide_eq_true_eq,witness,List.map_map,Function.comp_def,charge_eq]
  rfl

theorem safe_iff (is : List (Fin n)) (x : Fin n → ℕ) :
    safe (bounds G) (witness X G cap is x) = true ↔
    (G.rules X).Safe cap is x := by
  simp only [safe,bounds,Bool.and_eq_true,List.all_eq_true,List.mem_map,List.mem_finRange,
    forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,enough_iff]
  simp only [witness,List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,
    fits_iff]
  simp only [Sweep.Rules.Safe,entry,Layout.rules,decide_eq_true_eq,true_implies]
  grind

theorem filter_witness (is : List (Fin n)) (x : Fin n → ℕ) (t : ℚ) :
    (witness X G cap is x).filter (alive t) =
      witness X G cap (Sweep.during X is t) x := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have he : alive t (entry X G cap i (x i)) = decide (X.Active i t) :=
      Bool.eq_iff_iff.mpr ((alive_iff X G cap i (x i) t).trans decide_eq_true_iff.symm)
    simp only [witness,List.map_cons,List.filter_cons,he,Sweep.during] at ih ⊢
    split <;> simp [ih]

theorem feasible_eq (is : List (Fin n)) (x : Fin n → ℕ) :
    feasible (bounds G) (witness X G cap is x) =
      Sweep.checkStarts X (G.rules X) cap is x := by
  apply Bool.eq_iff_iff.mpr
  rw [feasible,List.all_eq_true,Sweep.checkStarts,List.all_eq_true]
  constructor
  · intro h i hi
    have hh := h _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
    rw [filter_witness,safe_iff] at hh
    exact decide_eq_true hh
  · intro h e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    rw [filter_witness,safe_iff]
    exact of_decide_eq_true (h i hi)

theorem key_eq (is rest : List (Fin n)) (x : Fin n → ℕ) :
    key (rest.map (item X)) (witness X G cap is x) =
    Sweep.key (Sweep.touches X.Meet) is rest x := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have he : ((rest.map (item X)).any (meet (item X i))) =
        (rest.any fun j => decide (Sweep.touches X.Meet i j)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true,List.mem_map,
        exists_exists_and_eq_and,meet_iff,decide_eq_true_eq]
    change ((entry X G cap i (x i) :: witness X G cap is x).filter
      (fun e => (rest.map (item X)).any (meet e.1))).map _ = _
    simp only [key,witness,Sweep.key,Sweep.frontier,List.filter_cons] at ih ⊢
    change List.map _ (ite (((rest.map (item X)).any (meet (item X i))) = true) _ _) = _
    rw [he]
    split <;> simp only [List.map_cons,ih]
    rfl

end DSA.Machine.SweepTape
