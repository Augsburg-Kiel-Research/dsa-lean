/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Parity
public import DSA.Hardness.JoinScale
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Function

@[expose] public section

/-!
# Sharp deficit of the parity construction

Consider a matching maximal under insertion among the rows used by a
double cover. Its deficit from the size of one part is at most a quarter
of the number of rows used once. This allows both unused rows and repeated
coordinate triples. The parity example attains the largest possible deficit.
-/

namespace DSA.Hardness.Parity
open Finset

variable {m q : ℕ} (v : Fin 3 → Fin m → Fin q)

noncomputable def matchingNumber : ℕ := by
  classical
  exact (univ.filter fun A : Finset (Fin m) => ∀ g, Set.InjOn (v g) ↑A).sup card

theorem matchingNumber_attained :
    ∃ M : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑M) ∧ M.card = matchingNumber v ∧
      ∀ A : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑A) → A.card ≤ M.card := by
  classical
  let S := univ.filter fun A : Finset (Fin m) => ∀ g, Set.InjOn (v g) ↑A
  have ne : S.Nonempty := ⟨∅,by simp [S]⟩
  obtain ⟨M,hM,best⟩ := S.exists_max_image card ne
  exact ⟨M,(mem_filter.mp hM).2,le_antisymm (le_sup hM) (Finset.sup_le best),
    fun A hA => best A (mem_filter.mpr ⟨mem_univ _,hA⟩)⟩

variable {v} {w : Fin m → ℕ} {M : Finset (Fin m)}

private theorem support_matching (v : Fin 3 → Fin m → Fin q) (w : Fin m → ℕ) :
    ∃ M : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑M) ∧ (∀ j ∈ M, 0 < w j) ∧
      ∀ i ∉ M, 0 < w i → ∃ g, ∃ j ∈ M, v g j = v g i := by
  classical
  let S := univ.filter fun A : Finset (Fin m) =>
    (∀ g, Set.InjOn (v g) ↑A) ∧ ∀ j ∈ A, 0 < w j
  have ne : S.Nonempty := ⟨∅,by simp [S]⟩
  obtain ⟨M,h,best⟩ := S.exists_max_image card ne
  obtain ⟨hM,pos⟩ := (mem_filter.mp h).2
  refine ⟨M,hM,pos,fun i hi hp => ?_⟩
  by_contra hn
  have good (g : Fin 3) : Set.InjOn (v g) ↑(insert i M) := by
    rw [coe_insert]
    exact (Set.injOn_insert (show i ∉ (M : Set (Fin m)) from hi)).mpr
      ⟨hM g,fun ⟨j,hj,e⟩ => hn ⟨g,j,hj,e⟩⟩
  have hc := best (insert i M) (mem_filter.mpr
    ⟨mem_univ _,good,by simpa only [forall_mem_insert] using And.intro hp pos⟩)
  simp only [card_insert_of_notMem hi,Nat.not_succ_le_self] at hc

/-- Count a selected row three times. Any omitted row of positive
weight shares at least one coordinate with a selected row, and hence
has weight one. Zero-weight rows do not contribute to the count. -/
theorem incidence_bound
    (cover : ∀ g x, (∑ i, if v g i = x then w i else 0) = 2)
    (pos : ∀ j ∈ M, 0 < w j)
    (touches : ∀ i ∉ M, 0 < w i → ∃ g, ∃ j ∈ M, v g j = v g i) :
    q ≤ M.card + (univ.filter fun i => w i = 1).card / 4 := by
  have weight : (∑ i, w i) = q*2 := by
    rw [← sum_fiberwise univ (v 0)]
    simp [sum_filter,cover]
  let hit (i : Fin m) (g : Fin 3) := ∑ j ∈ M, if v g i = v g j then w i else 0
  have each (g : Fin 3) : (∑ i, hit i g) = M.card * 2 := by
    unfold hit
    rw [sum_comm]
    simp [cover]
  have total : (∑ i, ∑ g, hit i g) = 3 * (M.card * 2) := by
    rw [sum_comm]
    simp [each]
  have incident (i : Fin m) (g : Fin 3) (j : Fin m) (hj : j ∈ M) (e : v g i = v g j) :
      w i ≤ hit i g := by
    have le := single_le_sum (s := M)
      (f := fun k => if v g i = v g k then w i else 0) (fun _ _ => Nat.zero_le _) hj
    simpa only [hit,ite_eq_left e] using le
  have point (i : Fin m) :
      2 * w i + (if i ∈ M then 2 else 0) ≤ (if w i = 1 then 1 else 0) + ∑ g, hit i g := by
    by_cases hi : i ∈ M
    · have h : 3 * w i ≤ ∑ g, hit i g := by
        simpa using sum_le_sum (s := univ) (fun g _ => incident i g i hi rfl)
      have hp := pos i hi
      rw [ite_eq_left hi]
      split <;> omega
    rw [ite_eq_right hi]
    by_cases hz : w i = 0
    · simp [hz]
    obtain ⟨g,j,hj,e⟩ := touches i hi (by omega)
    have ne : i ≠ j := by rintro rfl; exact hi hj
    have pair : w i + w j ≤ 2 := by
      calc
        _ = ∑ k ∈ ({i,j} : Finset (Fin m)), if v g k = v g j then w k else 0 := by
          simp [ne,e]
        _ ≤ ∑ k, if v g k = v g j then w k else 0 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
        _ = 2 := cover _ _
    have h := (incident i g j hj e.symm).trans
      (single_le_sum (f := hit i) (fun _ _ => Nat.zero_le _) (mem_univ g))
    have := pos j hj
    rw [ite_eq_left (show w i = 1 by omega)]
    omega
  have h := sum_le_sum (s := univ) (fun i _ => point i)
  rw [sum_add_distrib,← mul_sum,weight,sum_add_distrib,total,← sum_filter,← sum_filter] at h
  simp only [filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_one] at h
  omega

/-- Only triples used once in the cover can contribute to the deficit. -/
theorem double_cover_bound (cover : ∀ g x, (∑ i, if v g i = x then w i else 0) = 2) :
    q ≤ matchingNumber v + (univ.filter fun i => w i = 1).card / 4 := by
  obtain ⟨M,hM,pos,touches⟩ := support_matching v w
  obtain ⟨A,_,size,best⟩ := matchingNumber_attained v
  exact (incidence_bound cover pos touches).trans
    (Nat.add_le_add_right ((best M hM).trans_eq size) _)

theorem double_cover_length_bound (cover : ∀ g x, (∑ i, if v g i = x then w i else 0) = 2) :
    q ≤ matchingNumber v + m / 4 := by
  have h := card_le_univ (univ.filter fun i => w i = 1)
  rw [Fintype.card_fin] at h
  have := double_cover_bound cover
  omega

/-- For every list length the parity example has exactly the stated deficit.
The maximum is attained even when isolated triples are needed for padding. -/
theorem obstruction_exact (m : ℕ) :
    ∃ (q : ℕ) (v : Fin 3 → Fin m → Fin q) (w : Fin m → ℕ),
      q ≤ m ∧ (∀ i, 1 ≤ w i ∧ w i ≤ 2) ∧
      (∀ g x, (∑ i, if v g i = x then w i else 0) = 2) ∧
      matchingNumber v + m / 4 = q ∧ q - matchingNumber v = m / 4 := by
  obtain ⟨q,v,w,hq,hw,cover,bad⟩ := obstruction m
  obtain ⟨M,hM,he,_⟩ := matchingNumber_attained v
  have low := bad M hM
  have high := double_cover_length_bound cover
  exact ⟨q,v,w,hq,hw,cover,by omega,by omega⟩

/-- The same examples attain the bound in terms of rows used once. -/
theorem obstruction_sharp (m : ℕ) :
    ∃ (q : ℕ) (v : Fin 3 → Fin m → Fin q) (w : Fin m → ℕ),
      q ≤ m ∧ (∀ i, 1 ≤ w i ∧ w i ≤ 2) ∧
      (∀ g x, (∑ i, if v g i = x then w i else 0) = 2) ∧
      q - matchingNumber v = m / 4 ∧
      q - matchingNumber v = (univ.filter fun i => w i = 1).card / 4 := by
  obtain ⟨q,v,w,hq,hw,cover,_,he⟩ := obstruction_exact m
  have h := card_le_univ (univ.filter fun i => w i = 1)
  rw [Fintype.card_fin] at h
  have := double_cover_bound cover
  exact ⟨q,v,w,hq,hw,cover,he,by omega⟩

theorem fifth {ℓ : ℕ} (hm : 4 ≤ m) (ht : 2*m-1 = 3^ℓ) :
    m ≤ 5 * (m / 4) :=
  (show Joining.Family m ℓ (Nat.clog 2 m) (max 1 (Nat.clog 3 (Nat.clog 2 m))) from
    ⟨hm,ht,rfl,rfl⟩).deficit

end DSA.Hardness.Parity
