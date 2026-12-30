/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RankRAMRun

@[expose] public section

/-!
# The rank stream has the exact interleaved layout read by scatter
-/
namespace DSA.RAM.Sorting.Ranks
open Block Network Finset
open scoped DSA.RAM.Block
variable {N n i j L : ℕ} {x : Table} {v : Key} {I : Input} {s t : Store}
variable {xs : List ℕ}

def lookup (xs : List ℕ) (i : ℕ) := xs[i]?.getD 0
def rankZ (v : Key) (n i : ℕ) := (rank v n i : ℤ)
def amounts (v : Key) (n : ℕ) (xs : List ℕ) := rankZ v n ∘ lookup xs

theorem words_cons (v : Key) (n j : ℕ) (xs : List ℕ) :
    words v n (j::xs) = (j:ℤ) :: rankZ v n j :: words v n xs := rfl

theorem words_length (v : Key) (n : ℕ) (xs : List ℕ) : (words v n xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons j xs ih => simp [words_cons,ih,Nat.mul_succ]

theorem words_get (v : Key) (n : ℕ) (h : i < xs.length) :
    (words v n xs)[2*i]'(by rw [words_length];omega) = (xs[i]:ℤ) ∧
    (words v n xs)[2*i+1]'(by rw [words_length];omega) = rankZ v n xs[i] := by
  induction xs generalizing i with
  | nil => simp at h
  | cons j xs ih =>
    cases i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i =>
      have hi : i < xs.length := by simpa using h
      simpa only [words_cons,Nat.mul_succ,List.getElem_cons_succ] using ih hi

theorem lookup_eq (h : i < xs.length) : lookup xs i = xs[i] := by
  rw [lookup,List.getElem?_eq_getElem h,Option.getD_some]

theorem layout (v : Key) (h : xs.length = n) :
    (words v n xs).toArray = Scatter.source n (lookup xs) (amounts v n xs) := by
  apply Array.ext
  · rw [List.size_toArray,words_length,h,Scatter.size]
  intro k hk hk'
  rw [List.getElem_toArray]
  have hb : k < 2*n := by rwa [Scatter.size] at hk'
  obtain ⟨i,hi,he⟩ : ∃ i < n, k = 2*i ∨ k = 2*i+1 := ⟨k/2,by omega,by omega⟩
  have hh : i < xs.length := by omega
  rcases he with rfl|rfl
  · rw [Scatter.addr hi,lookup_eq hh]
    exact (words_get v n hh).1
  · rw [Scatter.val hi,amounts,Function.comp_apply,lookup_eq hh]
    exact (words_get v n hh).2

theorem addresses (hp : xs.Perm (List.range n)) :
    (∀ i < n, lookup xs i < n) ∧
    (∀ i < n, ∀ j < i, lookup xs j ≠ lookup xs i) ∧
    (∀ j < n, ∃ i < n, lookup xs i = j) := by
  have hl : xs.length = n := hp.length_eq.trans List.length_range
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have hh : i < xs.length := by omega
    rw [lookup_eq hh]
    exact List.mem_range.mp (hp.mem_iff.mp (List.getElem_mem hh))
  · intro i hi j hj
    have hd := hp.nodup_iff.mpr List.nodup_range
    rw [lookup_eq (show j < xs.length by omega),lookup_eq (show i < xs.length by omega)]
    exact fun he => (ne_of_lt hj) (hd.getElem_inj_iff.mp he)
  · intro j hj
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (hp.mem_iff.mpr (List.mem_range.mpr hj))
    exact ⟨i,by omega,(lookup_eq hi).trans he⟩

theorem interleaved (hp : Packed I v N) (hs : Sorted v x N) (hn : n ≤ N)
    (h : Initial x N n s) :
    let xs := labels x n N
    ∃ t, Exec I block s t (expense N (volume v x N)) ∧
      t.out.reverse.toArray = Scatter.source n (lookup xs) (amounts v n xs) ∧
      xs.Perm (List.range n) ∧ ordered v xs := by
  obtain ⟨t,he,hr⟩ := run hp hs hn h
  have hh := hs.real hn
  refine ⟨t,he,?_,hh⟩
  rw [hr.sent,List.reverse_reverse,layout v (hh.1.length_eq.trans List.length_range)]

end DSA.RAM.Sorting.Ranks
