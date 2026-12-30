/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAM
public import DSA.VectorSort
@[expose] public section

namespace DSA.RAM.Peak.Order
open Exact Exact.Term Block
open scoped DSA.RAM.Block

/-! A departure has an even sort key and an arrival has an odd
one. The chronological permutation thus respects half-open intervals,
including coincidences between the two kinds of endpoints. -/

variable {n : ℕ}

structure Sheet (n : ℕ) where
  left : Fin n → ℕ
  right : Fin n → ℕ
  h : Fin n → ℕ
  p : ℕ

namespace Sheet

def respective (S : Sheet n) (X : Instance (Fin n)) : Prop :=
  ∀ i j, S.left i < S.right j ↔ X.start i < X.stop j

def stamp (S : Sheet n) (j : ℕ) :=
  if h : j < n then S.left ⟨j,h⟩
  else if h : j-n < n then S.right ⟨_,h⟩ else 0

def key (S : Sheet n) (j : ℕ) := 2*S.stamp j + 1 - j/n

def index (x : Fin n × Bool) : ℕ := if x.2 then x.1.val else n+x.1.val

theorem index_lt (x : Fin n × Bool) : index x < 2*n := by
  unfold index
  split <;> omega

theorem index_bijective :
    Function.Bijective (fun x : Fin n × Bool => (⟨index x,index_lt _⟩ : Fin (2*n))) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp [mul_comm]⟩
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have he := congrArg Fin.val h
  cases a <;> cases b <;> simp only [index,Bool.false_eq_true,ite_false,ite_true] at he <;>
    first | omega | simp [show i = j by omega]

theorem mod_div (x : Fin n × Bool) :
    index x % n = x.1.val ∧ index x / n = if x.2 then 0 else 1 := by
  rcases x with ⟨i,b⟩
  have hp : 0 < n := Nat.zero_lt_of_lt i.isLt
  cases b
  · simp [index,Nat.add_div_left _ hp,Nat.mod_eq_of_lt i.isLt,Nat.div_eq_of_lt i.isLt]
  simp [index,Nat.mod_eq_of_lt i.isLt,Nat.div_eq_of_lt i.isLt]

theorem key_true (S : Sheet n) (i : Fin n) : S.key (index (i,true)) = 2*S.left i + 1 := by
  rw [key,(mod_div _).2]
  simp [stamp,index]

theorem key_false (S : Sheet n) (i : Fin n) : S.key (index (i,false)) = 2*S.right i := by
  rw [key,(mod_div _).2]
  simp [stamp,index]

variable {S : Sheet n} {X : Instance (Fin n)} {xs : List ℕ}

theorem order (hs : S.respective X) (hp : xs.Perm (List.range (2*n)))
    (ho : xs.Pairwise (fun i j => S.key i ≤ S.key j)) :
    ∃ e : Events n, e.Sorted X ∧
      ∀ i (hi : i < xs.length) (hj : i < 2*n), xs[i] = index (e ⟨i,hj⟩) := by
  have hl := hp.length_eq.trans List.length_range
  have hn := hp.nodup_iff.mpr List.nodup_range
  have hh (i : Fin (2*n)) : i.val < xs.length := by rw [hl]; exact i.isLt
  have hx (i : Fin (2*n)) : xs[i.val]'(hh i) < 2*n :=
    List.mem_range.mp (hp.mem_iff.mp (List.getElem_mem (hh i)))
  let f : Fin (2*n) → Fin (2*n) := fun i => ⟨_,hx i⟩
  have hf : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,rfl⟩
    intro i j h
    exact Fin.ext (hn.getElem_inj_iff.mp (congrArg Fin.val h))
  let r := Equiv.ofBijective _ (index_bijective (n := n))
  let e : Events n := (Equiv.ofBijective f hf).trans r.symm
  have he (i : Fin (2*n)) : xs[i.val]'(hh i) = index (e i) := by
    change (f i).val = (r (r.symm (f i))).val
    rw [r.apply_symm_apply]
  refine ⟨e,?_,fun i _ h => he ⟨i,h⟩⟩
  have hu (x y : Fin n × Bool) (lt : (e.symm x).val < (e.symm y).val) :
      S.key (index x) ≤ S.key (index y) := by
    have := List.pairwise_iff_getElem.mp ho _ _ (hh _) (hh _) lt
    simpa only [he,e.apply_symm_apply] using this
  intro i j
  rw [← hs i j,Events.rank,Events.rank]
  have hne : (e.symm (i,true)).val ≠ (e.symm (j,false)).val := by
    intro h
    have := e.symm.injective (Fin.ext h)
    simp at this
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hu _ _ hlt
    rw [key_true,key_false] at this
    omega
  have := hu _ _ hgt
  rw [key_false,key_true] at this
  omega

end Sheet

end DSA.RAM.Peak.Order
