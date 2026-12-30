/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMSortRun
public import DSA.HeightRAMInput

@[expose] public section

namespace DSA.RAM.Sorting
open Block Network
open scoped DSA.RAM.Block

variable {I : Input} {s t : Store} {n i j l L : ℕ} {v : Key}

open Finset
variable {N : ℕ}

theorem volume_input (hp : Packed I v N) : volume v id N = inputLength I + N := by
  let f (i : ℕ) := bits (I[i]?.getD 0)
  have he : inputLength I = ∑ i ∈ range (2*N), f i := by
    rw [← hp.size,inputLength,← Fin.sum_univ_eq_sum_range,← List.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp [f]
  have aux (k : ℕ) (hk : k ≤ N) : ∑ i ∈ range (2*k), f i + k = volume v id k := by
    induction k with
    | zero => simp [volume]
    | succ k ih =>
      have h₀ : 2*k < I.size := by rw [hp.size];omega
      have h₁ : 2*k+1 < I.size := by rw [hp.size];omega
      rw [show 2*(k+1) = 2*k+1+1 by omega,sum_range_succ,sum_range_succ]
      have h := ih (by omega)
      unfold volume at h ⊢
      rw [sum_range_succ]
      simp only [f,Array.getElem?_eq_getElem h₀,Array.getElem?_eq_getElem h₁,Option.getD_some,
        hp.num k h₀,hp.den k h₁,weight,id_eq] at h ⊢
      omega
  rw [he,aux N le_rfl]

def keys (v : Key) (n : ℕ) := pad v n (padded n)
def data (v : Key) (n : ℕ) := input (keys v n) (padded n)

theorem padded_volume (v : Key) (n : ℕ) :
    volume (keys v n) id (padded n) =
    volume v id n + (padded n - 1 - n)*4 + (bits n + 3) := by
  have hn := pad_lt n
  let f := fun i => weight (keys v n) (id i)
  have he : ∑ i ∈ range n, f i = volume v id n := by
    apply sum_congr rfl
    intro i hi
    simp [f,keys,pad,weight,mem_range.mp hi]
  have hf (i : ℕ) (hi : i < padded n - 1 - n) : f (n+i) = 4 := by
    have hh : keys v n (n+i) = 0 := by
      simp [keys,pad,show n+i+1 ≠ padded n by omega]
    change bits (keys v n (n+i)).num + bits (keys v n (n+i)).den + 1 = 4
    rw [hh]
    rfl
  have hg : f (padded n - 1) = bits n + 3 := by
    have hh : keys v n (padded n-1) = (n:ℚ) := by
      simp [keys,pad,show ¬padded n-1<n by omega,show padded n-1+1=padded n by omega]
    simp only [f,weight,id_eq,hh,Rat.num_natCast,Rat.den_natCast]
    rfl
  change ∑ i ∈ range (padded n), f i = _
  rw [show range (padded n) = range ((padded n-1)+1) by rw [Nat.sub_add_cancel (by omega)],
    sum_range_succ,hg]
  have he' : ∑ i ∈ range (padded n-1), f i =
      ∑ i ∈ range (n+(padded n-1-n)), f i := by rw [Nat.add_sub_of_le (by omega)]
  rw [he',sum_range_add,he,sum_congr rfl (fun i hi => hf i (mem_range.mp hi))]
  simp

theorem data_cost (v : Key) (n : ℕ) :
    inputLength (data v n) ≤ 10*(inputLength (input v n)+1) := by
  have h := padded_volume v n
  rw [volume_input (packed _ _),volume_input (packed _ _)] at h
  have hi := Height.words_le (input v n)
  rw [(packed v n).size] at hi
  have := pad_le n
  have hn : bits n ≤ n+1 := by simpa [bits] using Nat.size_le_self n
  unfold data
  omega

end DSA.RAM.Sorting
