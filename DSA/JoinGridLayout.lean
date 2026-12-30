/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinGrid

@[expose] public section

/-!
# An exact packing before joining

One column is one contiguous band of a addresses. Before its central
units arrive, each address houses an individual designated unit. After
their departure, triples occupy consecutive blocks in the band.
-/

namespace DSA.Join.Grid

variable {a b : ℕ}

def column : Old a b → ℕ := Sum.elim (fun c => c.2.val)
  (Sum.elim (fun r => 2*r.1.2.val+r.2.val) (fun u => u.2.val))

def row : Old a b → ℕ := Sum.elim (fun c => c.1.val)
  (Sum.elim (fun r => r.1.1.val) (fun u => 3*u.1.val))

def depth : Old a b → ℕ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (fun _ => 3))

def oldAddress (i : Old a b) := a * column i + row i

theorem integral : (original a b).Integral depth := by
  rintro (i|i|i) <;> simp [depth,original,cut,joined,width]

theorem column_lt (i : Old a b) : column i < b := by
  rcases i with c|r|u <;> simp only [column,Sum.elim_inl,Sum.elim_inr] <;> omega

theorem row_le (i : Old a b) : row i + depth i ≤ a := by
  rcases i with c|r|u <;> simp only [row,depth,Sum.elim_inl,Sum.elim_inr] <;> omega

theorem below (i : Old a b) (j : ℕ) (h : column i < j) : oldAddress i + depth i ≤ a*j := by
  rw [oldAddress,add_assoc]
  refine (Nat.add_le_add_left (row_le i) _).trans ?_
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ h

theorem same_column {i j : Old a b} (he : column i = column j) (hn : i ≠ j)
    (hm : (original a b).Meet i j) :
    row i + depth i ≤ row j ∨ row j + depth j ≤ row i := by
  have hh := (meet (joinTag i) (joinTag j)).mp hm
  rcases i with x|x|x <;> rcases j with y|y|y <;>
    simp only [column,row,depth,Sum.elim_inl,Sum.elim_inr,joinTag,Sum.map_inl,Sum.map_inr,
      id_eq,first,last,ne_eq,Sum.inl.injEq,Sum.inr.injEq,Prod.ext_iff,Fin.ext_iff] at he hn hh ⊢
    <;> omega

theorem old_feasible (a b : ℕ) : (original a b).Feasible (↑(a*b:ℕ)) := by
  classical
  have hv : Sweep.Valid (original a b).Meet depth (a*b)
      (Finset.univ : Finset (Old a b)).toList oldAddress := by
    refine ⟨fun i _ => below i b (column_lt i),?_⟩
    intro i _ j _ hn hm
    rcases lt_trichotomy (column i) (column j) with hl|he|hl
    · exact Or.inl ((below i _ hl).trans (Nat.le_add_right _ _))
    · rw [oldAddress,oldAddress,he,add_assoc,add_assoc]
      exact (same_column he hn hm).imp (Nat.add_le_add_left · _) (Nat.add_le_add_left · _)
    · exact Or.inr ((below j _ hl).trans (Nat.le_add_right _ _))
  exact ⟨_,integral.fits (by simp) hv⟩

theorem peaks (a b : ℕ) :
    (original a b).peak = ↑(a*b:ℕ) ∧ (joined a b).peak = ↑(a*b:ℕ) ∧
    opt (original a b) = ↑(a*b:ℕ) := by
  have he := (formed a b).peak
  have hv := (central_load a b).ge.trans ((joined a b).load_le_peak a)
  have hl := hv.trans_eq he
  have ho := opt_le (old_feasible a b)
  have hu := (peak_le_opt (original a b)).trans ho
  have hp := le_antisymm (by exact_mod_cast hu : (original a b).peak ≤ ↑(a*b:ℕ)) hl
  exact ⟨hp,he.trans hp,le_antisymm ho (le_trans (by exact_mod_cast hl) (peak_le_opt _))⟩

end DSA.Join.Grid
