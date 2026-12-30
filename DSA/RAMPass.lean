/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMScanBudget

@[expose] public section

namespace DSA.RAM.Sorting
open Block Network
open scoped DSA.RAM.Block

variable {I : Input} {s t : Store} {n i j l L : ℕ} {v : Key}

variable {a h d : ℕ} {x : Table}

def scan : Cmd := .loop ⟨.less,6,3⟩ scanStep

theorem scan_pass (hp : Packed I v n) (q : Valid v x n L h d)
    (hc : Control s n h d 0) (ho : s.out = []) (hm : Holds s x n) :
    ∃ t y, Exec I scan s t (scanCost n L) ∧ Control t n h d n ∧ t.out = [] ∧ Holds t y n ∧
      TableOK y n ∧ volume v y n = volume v x n ∧ Stage v n h d x y := by
  let R := Current v x n h d
  have hh : R 0 s := ⟨hc,ho,x,Partial.start ..,hm⟩
  have test (i : ℕ) (hi : i ≤ n) (u : Store) (hu : R i u) :
      ((Test.mk .less 6 3).eval u = true ↔ i < n) ∧ (Test.mk .less 6 3).cost u ≤ 2*cap n+1 := by
    have ht := counter_test hi hu.ctrl.index hu.ctrl.count
    exact ⟨ht.1,ht.2.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (short (by omega))) _)⟩
  obtain ⟨t,he,ht⟩ := iterate R (stepCost v x n L d) test (fun _ hi _ h => step_spec hp q hi h) hh
  obtain ⟨y,hy,hu⟩ := ht.arr
  exact ⟨t,y,he.weaken (sum_cost q),ht.ctrl,ht.empty,hu,
    hy.valid le_rfl q.divides q.stride q.small,stage_volume hy.finish q.stride q.divides,hy.finish⟩

/-- Reset the scan counter. The incoming counter can be arbitrary. -/
def pass : Cmd := .atom (.intConst 6 0) ▷ scan

theorem pass_spec (hp : Packed I v n) (q : Valid v x n L h d)
    (hc : Control s n h d a) (ho : s.out = []) (hm : Holds s x n) :
    ∃ t y, Exec I pass s t (3+scanCost n L) ∧ Control t n h d n ∧ t.out = [] ∧ Holds t y n ∧
      TableOK y n ∧ volume v y n = volume v x n ∧ Stage v n h d x y := by
  have he := Exec.const I s 6 0
  have hh : Control (s.put 6 0) n h d 0 := by
    constructor <;> simp [Frame.put,Function.update,hc.zero,hc.one,hc.two,hc.count,hc.half,hc.stride]
  obtain ⟨t,y,ht,hy⟩ := scan_pass hp q hh ho hm
  exact ⟨t,y,he.seq ht,hy⟩

end DSA.RAM.Sorting
