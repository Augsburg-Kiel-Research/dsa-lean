/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinShort

@[expose] public section

/-!
# The unjoined instance attains the peak

Index the central addresses by the second prefix order. On the first
side assign each unit to the address of a central label that has not
yet arrived. On the second side use the free consecutive suffix.
-/

namespace DSA.Join.Short

variable {n : ℕ}

def partner (v : Filler n 2 × Fin 2) : Fin n :=
  ⟨v.1.1.val+2*v.1.2.val+v.2.val,by omega⟩

variable {s : ℕ} (σ : Equiv.Perm (Fin n)) (hs : 0 < s)

def row : Old n s → ℕ := Sum.elim (fun i => (σ.symm i).val)
  (Sum.elim (fun v => (σ.symm (partner v)).val) (fun u => u.1.val + u.2.val*s))

def depth : Old n s → ℕ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (fun _ => s))

theorem integral : (original σ hs).Integral depth := by
  rintro (i|i|i) <;> simp [depth,original,cut,joined,width]

include hs in
theorem top (i : Old n s) : row σ i + depth i ≤ n := by
  rcases i with c|v|u <;> simp only [row,depth,Sum.elim_inl,Sum.elim_inr]
  · exact (σ.symm c).isLt
  · exact (σ.symm (partner v)).isLt
  · have h := (Nat.le_div_iff_mul_le hs).mp (show u.2.val + 1 ≤ (n-u.1.val)/s from u.2.isLt)
    rw [add_mul,one_mul] at h
    omega

theorem unused (c : Fin n) (v : Filler n 2 × Fin 2)
    (h : c.val+1 < v.1.1.val+1) : (σ.symm c).val ≠ (σ.symm (partner v)).val := by
  intro he
  have hh : c.val = (partner v).val := congrArg Fin.val (σ.symm.injective (Fin.ext he))
  unfold partner at hh
  simp only at hh
  omega

theorem partners (v w : Filler n 2 × Fin 2) (he : v.1.1.val = w.1.1.val)
    (hn : v ≠ w) : (σ.symm (partner v)).val ≠ (σ.symm (partner w)).val := by
  intro hh
  have hi := congrArg Fin.val (σ.symm.injective (Fin.ext hh))
  rcases v with ⟨⟨i,p⟩,j⟩
  rcases w with ⟨⟨i',q⟩,k⟩
  change i.val = i'.val at he
  have hei := Fin.ext he
  subst i'
  simp only [partner] at hi
  have hp : p = q := Fin.ext (by omega)
  have hj : j = k := Fin.ext (by omega)
  exact hn (by rw [hp,hj])

theorem distinct (u v : Filler n s) (he : u.1.val = v.1.val) (hn : u ≠ v) :
    u.1.val + u.2.val*s + s ≤ v.1.val + v.2.val*s ∨
    v.1.val + v.2.val*s + s ≤ u.1.val + u.2.val*s := by
  rcases u with ⟨i,p⟩
  rcases v with ⟨j,q⟩
  change i.val = j.val at he
  have hh := Fin.ext he
  subst j
  have hp : p.val ≠ q.val := fun h => hn (by rw [Fin.ext h])
  simp only [add_assoc,add_le_add_iff_left]
  rcases lt_or_gt_of_ne hp with h|h
  · left
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right s h
  · right
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right s h

theorem sep {i j : Old n s} (hn : i ≠ j) (hm : (original σ hs).Meet i j) :
    row σ i + depth i ≤ row σ j ∨ row σ j + depth j ≤ row σ i := by
  have hh := (meet σ hs (joinTag i) (joinTag j)).mp hm
  rcases i with c|v|u <;> rcases j with d|w|t <;>
    simp only [row,depth,Sum.elim_inl,Sum.elim_inr,joinTag,Sum.map_inl,Sum.map_inr,
      id_eq,first,last,ne_eq,Sum.inl.injEq,Sum.inr.injEq] at hn hh ⊢
  · have hne : (σ.symm c).val ≠ (σ.symm d).val := fun e => hn (σ.symm.injective (Fin.ext e))
    omega
  · have := unused σ c w hh.1
    omega
  · omega
  · have := unused σ d v hh.2
    omega
  · have := partners σ v w (by omega) hn
    omega
  · omega
  · omega
  · omega
  · exact distinct u t (by omega) hn

theorem old_feasible : (original σ hs).Feasible n := by
  classical
  have hv : Sweep.Valid (original σ hs).Meet depth n
      (Finset.univ : Finset (Old n s)).toList (row σ) :=
    ⟨fun i _ => top σ hs i,fun _ _ _ _ => sep σ hs⟩
  exact ⟨_,(integral σ hs).fits (by simp) hv⟩

theorem peaks : (original σ hs).peak = n ∧ (joined σ hs).peak = n ∧ opt (original σ hs) = n := by
  have he := (formed σ hs).peak
  have hv := (central_load σ hs).ge.trans ((joined σ hs).load_le_peak n)
  have hl := hv.trans_eq he
  have ho := opt_le (old_feasible σ hs)
  have hu := (peak_le_opt (original σ hs)).trans ho
  have hp := le_antisymm (by exact_mod_cast hu : (original σ hs).peak ≤ n) hl
  exact ⟨hp,he.trans hp,le_antisymm ho (le_trans (by exact_mod_cast hl) (peak_le_opt _))⟩

end DSA.Join.Short
