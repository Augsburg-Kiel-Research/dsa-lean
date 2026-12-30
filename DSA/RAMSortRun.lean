/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMLabels

@[expose] public section

namespace DSA.RAM.Sorting
open Block Network
open scoped DSA.RAM.Block

variable {I : Input} {s t : Store} {n i j l L : ℕ} {v : Key}

variable {k N : ℕ}

theorem lane_id (n : ℕ) : lane id 0 1 n = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lane_add,ih,List.range_succ]
    simp [lane]

def sortBlock : Cmd := init ▷ labels ▷ widths

def sortCost (N k L : ℕ) :=
  (20+cap N+divideCost N) + (labelsCost N + (k+1)*((k+3)*unitCost N L))

theorem sort_spec (hp : Packed I v N) (hn : N = 2^k) (hv : volume v id N = L) :
    ∃ t x, Exec I sortBlock {} t (sortCost N k L) ∧ (∃ d, Control t N N d N) ∧
      t.out = [] ∧ Holds t x N ∧ (lane x 0 1 N).Perm (List.range N) ∧
      ordered v (lane x 0 1 N) ∧ volume v x N = L := by
  subst N
  obtain ⟨s,he,hc,ho⟩ := init_spec hp
  obtain ⟨u,hu,hh⟩ := labels_spec I hc ho
  have hc' : Control u (2^k) (2^0) 0 (2^k) := hh.ctrl
  obtain ⟨t,x,ht,hd,ho',hm,_,_,hg⟩ :=
    widths_spec hp (by rw [zero_add] : 2^k = 2^(0+k)) hc' hh.empty hh.arr
      (fun _ hi => hi) hv.le (.start id)
  rw [zero_add] at hg ht
  obtain ⟨ho'',hp'⟩ := hg.sorted
  rw [lane_id] at hp'
  refine ⟨t,x,he.seq (hu.seq ht),hd,ho',hm,hp',ho'',?_⟩
  rw [← hv]
  have hw (y : Table) (m : ℕ) :
      ((lane y 0 1 m).map (weight v)).sum = volume v y m := by
    induction m with
    | zero => simp [lane,volume]
    | succ m ih =>
      rw [lane_add,List.map_append,List.sum_append,ih]
      simp [lane,volume,Finset.sum_range_succ]
  rw [← hw,← hw,lane_id]
  exact (hp'.map (weight v)).sum_eq

/-- The non-data records use the same representation as data. The
last numerator stores the original length. We sort all labels and
drop the ones at least n in the rank scan. -/
def pad (v : Key) (n N : ℕ) : Key := fun i =>
  if i < n then v i else if i+1 = N then (n:ℚ) else 0

def padded (n : ℕ) := 2^n.size

theorem pad_lt (n : ℕ) : n < padded n := Nat.lt_size_self n

theorem pad_le (n : ℕ) : padded n ≤ 2*n+1 := by
  unfold padded
  cases h : n.size with
  | zero => simp
  | succ k =>
    have := Nat.lt_size.mp (show k < n.size by omega)
    rw [pow_succ]
    omega

def original : Cmd :=
  .atom (.inputSize 19) ▷ .atom (.intBinary .sub 19 19 2) ▷ .atom (.inputWord 19 19)

theorem original_spec {d : ℕ} (hp : Packed I (pad v n N) N) (hn : n < N)
    (hc : Control s N N d N) :
    Exec I original s (s.put 19 n) (7*cap N+3) := by
  let a := s.put 19 (2*N:ℕ)
  let b := a.put 19 (2*(N-1):ℕ)
  have he := Exec.length I s 19
  rw [hp.size] at he
  have hsub : (↑(2*N:ℕ):ℤ)-2 = ↑(2*(N-1):ℕ) := by omega
  have hf := Exec.binary I a .sub 19 19 2 (by simp)
  rw [show a.reg 19 = ↑(2*N:ℕ) by simp [a,Frame.put],
    show a.reg 2 = 2 by simp [a,Frame.put,Function.update,hc.two],
    show evaluateInt .sub (2*N:ℕ) 2 = ↑(2*(N-1):ℕ) from hsub] at hf
  have hi : 2*(N-1) < I.size := by rw [hp.size];omega
  have hg := Exec.read I b 19 19 (2*(N-1)) (by simp [b,Frame.put]) hi
  rw [hp.num _ hi,show pad v n N (N-1) = (n:ℚ) by
    simp [pad,show ¬N-1<n by omega,show N-1+1=N by omega],Rat.num_natCast] at hg
  rw [show b.put 19 n = s.put 19 n by simp [b,a,Frame.put]] at hg
  refine (he.seq (hf.seq hg)).weaken ?_
  rw [price,evaluateInt,hsub]
  dsimp only
  have := short (n := N) (i := 2*N) (by omega)
  have := short (n := N) (i := 2*(N-1)) (by omega)
  have := short (n := N) (i := n) (by omega)
  have := show bits 2 ≤ cap N from short (i := 2) (by omega)
  omega

end DSA.RAM.Sorting
