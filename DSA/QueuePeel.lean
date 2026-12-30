/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueChains

@[expose] public section

/-!
# Successive disjoint longest chains

Group chains by the binary order of their length. All the chains in
one group together have nesting depth less than twice the group's lower
length threshold. Indeed, the first chain of the group was longest in
a family still containing the whole group.
-/

namespace DSA.Queue
open Machine.Boxing

def rest (xs : Chain) := xs.filter fun i => !decide (i ∈ longest xs)

def peel : ℕ → Chain → Table
  | 0, _ => []
  | k+1, xs => longest xs :: peel k (rest xs)

def chains (xs : Chain) := peel xs.length xs

variable {xs c : Chain} {n b : ℕ}

theorem rest_sub (xs : Chain) : (rest xs).Sublist xs := List.filter_sublist

theorem rest_perm (hx : xs.Nodup) : (longest xs ++ rest xs).Perm xs := by
  let f := fun i => decide (i ∈ longest xs)
  have he : (longest xs).Perm (xs.filter f) := by
    refine (List.perm_ext_iff_of_nodup (longest_spec xs).1.nodup (hx.filter _)).mpr ?_
    intro i
    simp [f]
    exact fun h => (longest_spec xs).2.1 h
  exact (he.append_right _).trans (List.filter_append_perm f xs)

theorem rest_length (hx : xs.Nodup) (hl : xs.length ≤ n+1) : (rest xs).length ≤ n := by
  by_cases hn : xs = []
  · simp [hn,rest]
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil xs hn
  have hp := (longest_spec xs).2.2 [i] (by simpa) (by simp)
  have he := (rest_perm hx).length_eq
  rw [List.length_append] at he
  simp at hp
  omega

theorem peel_perm (hx : xs.Nodup) (hn : xs.length ≤ n) : (peel n xs).flatten.Perm xs := by
  induction n generalizing xs with
  | zero =>
    have he : xs = [] := by simpa using hn
    simp [he,peel]
  | succ n ih =>
    rw [peel,List.flatten_cons]
    exact ((ih (hx.sublist (rest_sub xs)) (rest_length hx hn)).append_left _).trans (rest_perm hx)

theorem chains_perm (hx : xs.Nodup) : (chains xs).flatten.Perm xs := peel_perm hx le_rfl

theorem peel_valid (n : ℕ) (xs : Chain) : Valid xs (peel n xs) := by
  induction n generalizing xs with
  | zero => simp [Valid,peel]
  | succ n ih =>
    intro c hc
    rcases List.mem_cons.mp hc with he | hm
    · rw [he]
      exact ⟨(longest_spec xs).1,(longest_spec xs).2.1⟩
    obtain ⟨h,s⟩ := ih (rest xs) c hm
    exact ⟨h,s.trans (rest_sub xs).subset⟩

theorem chains_valid (xs : Chain) : Valid xs (chains xs) := peel_valid _ _

def pool (ts : Table) (b : ℕ) := (ts.filter fun c => decide (c.length.log2 = b)).flatten

theorem pool_mem {ts : Table} (hc : c ∈ ts) : c ⊆ pool ts c.length.log2 :=
  fun _ hi => List.mem_flatten.mpr ⟨_,List.mem_filter.mpr ⟨hc,decide_eq_true rfl⟩,hi⟩

theorem pool_sub (n : ℕ) (xs : Chain) (b : ℕ) : pool (peel n xs) b ⊆ xs := by
  intro i hi
  obtain ⟨c,hc,hm⟩ := List.mem_flatten.mp hi
  exact (peel_valid n xs c (List.mem_filter.mp hc).1).2 hm

theorem pool_depth (n : ℕ) (xs : Chain) (b : ℕ) :
    (longest (pool (peel n xs) b)).length < 2^(b+1) := by
  induction n generalizing xs with
  | zero =>
    have hl := (longest_spec (pool (peel 0 xs) b)).1.nodup.length_le_of_subset
      (longest_spec _).2.1
    exact lt_of_le_of_lt hl (show 0 < (2:ℕ)^(b+1) by positivity)
  | succ n ih =>
    by_cases h : (longest xs).length.log2 = b
    · have hlt : (longest xs).length < 2^(b+1) := h ▸ Nat.lt_log2_self
      exact lt_of_le_of_lt ((longest_spec xs).2.2 _
        ((longest_spec _).2.1.trans (pool_sub _ _ _)) (longest_spec _).1) hlt
    · have he : pool (peel (n+1) xs) b = pool (peel n (rest xs)) b := by
        simp [pool,peel,h]
      rw [he]
      apply ih

def shift (Q b : ℕ) := 2^b / Q

def bin (ts : Table) (Q b : ℕ) (i : Item) :=
  rank (pool ts b) i / (shift Q b + 1)

theorem bin_lt {Q : ℕ} (hQ : 0 < Q) (xs : Chain) (b : ℕ) (i : Item) :
    bin (chains xs) Q b i < 2 * Q := by
  apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
  refine lt_trans ((rank_le (pool (chains xs) b) i).trans_lt (pool_depth _ xs b)) ?_
  rw [pow_succ',mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_mul_div_succ _ hQ) (by decide)

theorem log_mono {m n : ℕ} (h : m ≤ n) : m.log2 ≤ n.log2 := by
  by_cases hz : m = 0
  · simp [hz]
  exact Nat.le_of_lt_succ ((Nat.log2_lt hz).mpr (h.trans_lt Nat.lt_log2_self))

theorem bucket_le (hc : c ∈ chains xs) : c.length.log2 ≤ xs.length.log2 := by
  obtain ⟨hg,hs⟩ := chains_valid xs c hc
  exact log_mono (hg.nodup.length_le_of_subset hs)

end DSA.Queue
