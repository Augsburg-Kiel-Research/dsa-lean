/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RankRAMTime
public import DSA.RAMSortLength

@[expose] public section

/-!
# Compiled endpoint ranking in two stages

The first fixed program sorts the padded records, reads the original
length and emits the label/rank stream. The second fixed program
scatters this stream. No mathematical operation intervenes between
the output words of the first program and the input words of the second.
-/
namespace DSA.RAM.Sorting.Ranks
open Block Network Finset
open scoped DSA.RAM.Block
variable {N n i j L : ℕ} {x : Table} {v : Key} {I : Input} {s t : Store}

def main : Cmd := (sortBlock ▷ original) ▷ block
def program := main.program
def total (v : Key) (n : ℕ) := volume (keys v n) id (padded n)

def fuel (n L : ℕ) := timeBound main
  ((sortCost (padded n) n.size L + (7*cap (padded n)+3)) + budget (padded n) L)

def first (v : Key) (n : ℕ) := runFor program (data v n) (fuel n (total v n))
def second (v : Key) (n : ℕ) := routed n (result (first v n)).toArray

theorem prepared (v : Key) (n : ℕ) :
    let N := padded n
    ∃ s x, Exec (data v n) (sortBlock ▷ original) {} s
        (sortCost N n.size (total v n) + (7*cap N+3)) ∧
      Sorted (keys v n) x N ∧ Initial x N n s ∧ volume (keys v n) x N = total v n := by
  let N := padded n
  have hp : Packed (data v n) (keys v n) N := packed _ _
  obtain ⟨s,x,he,⟨d,hc⟩,ho,hm,hp',hs,hv⟩ := sort_spec hp (k:=n.size) rfl rfl
  have hr := original_spec (v:=v) hp (pad_lt n) hc
  refine ⟨s.put 19 n,x,he.seq hr,⟨hp',hs⟩,?_,hv⟩
  refine ⟨?_,?_,?_,?_,?_,ho,hm⟩ <;>
    simp [Frame.put,Function.update,hc.zero,hc.one,hc.two,hc.count,N]

theorem rank_keys (v : Key) (n : ℕ) :
    (List.range n).map (rankZ (keys v n) n) = (List.range n).map (rankZ v n) := by
  apply List.map_congr_left
  intro i hi
  have hh : i < n := List.mem_range.mp hi
  rw [rankZ,rankZ,rank_count,rank_count]
  congr 2
  exact filter_congr (fun j hj => by simp [keys,pad,hh,mem_range.mp hj])

theorem program_spec (v : Key) (n : ℕ) :
    (first v n).status = .halted ∧ (second v n).status = .halted ∧
      result (second v n) = (List.range n).map (rankZ v n) ∧
      (first v n).time + (second v n).time ≤ fuel n (total v n) + Scatter.routing n := by
  obtain ⟨s,x,he,hs,h,hv⟩ := prepared v n
  have hp : Packed (data v n) (keys v n) (padded n) := packed _ _
  rw [← rank_keys v n]
  exact compose_le hp hs (pad_lt n).le h he hv.le

theorem endpoint_spec (X : Instance (Fin n)) :
    let v := endpoint X
    (first v (n+n)).status = .halted ∧ (second v (n+n)).status = .halted ∧
      result (second v (n+n)) = output X ∧
      (first v (n+n)).time + (second v (n+n)).time ≤
        fuel (n+n) (total v (n+n)) + Scatter.routing (n+n) := by
  rw [← endpoint_order X (v:=endpoint X) (by intro i;simp [endpoint])]
  exact program_spec _ _

end DSA.RAM.Sorting.Ranks
