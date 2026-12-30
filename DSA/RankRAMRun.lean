/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RankRAMStep

@[expose] public section

/-!
# A single RAM block for the post-sort rank scan

Register 19 supplies the unpadded record count. The other input registers
are the constants zero, one, two and the padded count in positions 0–3.
Memory holds the permutation after sorting. The proof covers an empty
input, equal keys, and real and dummy keys interleaved in any order.
-/
namespace DSA.RAM.Sorting.Ranks
open Block Network Finset
open scoped DSA.RAM.Block
variable {N n i j L : ℕ} {x : Table} {v : Key} {I : Input} {s t : Store}

structure Initial (x : Table) (N n : ℕ) (s : Store) : Prop where
  zero : s.reg 0 = 0
  one : s.reg 1 = 1
  two : s.reg 2 = 2
  count : s.reg 3 = N
  real : s.reg 19 = n
  sent : s.out = []
  memory : Holds s x N

def init : Cmd :=
  .atom (.intMove 4 19) ▷ .atom (.intConst 5 0) ▷ .atom (.intConst 6 0) ▷
  .atom (.intConst 7 0) ▷ .atom (.intConst 9 0)

def guard : Test 20 := ⟨.less,5,3⟩
def block : Cmd := init ▷ .loop guard body

theorem init_spec (hn : n ≤ N) (h : Initial x N n s) :
    ∃ t, Exec I init s t (10*(cap N+1)) ∧ Ready v x N n 0 t := by
  have he := Exec.move I s 4 19
  rw [h.real] at he
  refine ⟨_,(he.seq ((Exec.const I _ 5 0).seq ((Exec.const I _ 6 0).seq
    ((Exec.const I _ 7 0).seq (Exec.const I _ 9 0))))).weaken ?_,?_⟩
  · have hh := short (n:=N) (i:=n) (by omega)
    rw [show bits 0 = 1 from rfl]
    have hb : 1 ≤ cap N := Nat.succ_pos _
    omega
  · refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,h.memory⟩,?_,?_,?_⟩ <;>
      simp [Frame.put,Function.update,h.zero,h.one,h.two,h.count,h.sent,
        labels_zero,words,prev,old]

theorem run (hp : Packed I v N) (hs : Sorted v x N) (hn : n ≤ N)
    (h : Initial x N n s) :
    ∃ t, Exec I block s t (expense N (volume v x N)) ∧ Ready v x N n N t := by
  obtain ⟨u,he,hu⟩ := init_spec (I:=I) (v:=v) hn h
  obtain ⟨t,ht,hr⟩ := iterate (t:=guard) (a:=body) (c:=2*cap N+1) (N:=N) (I:=I)
    (Ready v x N n) (fun i => stepCost N (2*volume v x N) (traffic v x n i))
    (fun _ hi _ hh => hh.check hi) (fun _ hi _ hh =>
      body_spec hp hs hn hi hh (traffic_bound hi)) hu
  exact ⟨t,(he.seq ht).weaken (step_sum v x n N),hr⟩

def records (v : Key) (n : ℕ) (xs : List ℕ) := xs.map fun i => (i,rank v n i)
def stream (ps : List (ℕ × ℕ)) := ps.flatMap fun p => [(p.1:ℤ),(p.2:ℤ)]

theorem words_eq (v : Key) (n : ℕ) (xs : List ℕ) :
    words v n xs = stream (records v n xs) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simpa [words,stream,records] using ih

/-- The scan emits label/rank pairs ordered by key. Each rank counts
all strictly smaller real keys, with multiplicity. -/
theorem scan_spec (hp : Packed I v N) (hs : Sorted v x N) (hn : n ≤ N)
    (h : Initial x N n s) :
    ∃ t ps, Exec I block s t (expense N (volume v x N)) ∧
      t.out.reverse = stream ps ∧
      ps.Perm ((List.range n).map fun i => (i,((range n).filter fun j => v j < v i).card)) ∧
      ordered v (ps.map Prod.fst) := by
  obtain ⟨t,he,hr⟩ := run hp hs hn h
  obtain ⟨ha,hb⟩ := hs.real hn
  refine ⟨t,records v n (labels x n N),he,?_,?_,?_⟩
  · rw [hr.sent,List.reverse_reverse,words_eq]
  · simpa only [records,rank_count] using ha.map (fun i => (i,rank v n i))
  · simpa [records,Function.comp_def] using hb

end DSA.RAM.Sorting.Ranks
