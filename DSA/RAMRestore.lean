/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMScatterRun

@[expose] public section

namespace DSA.RAM.Scatter
open Block Finset
open scoped DSA.RAM.Block
variable {n : ℕ} {a : ℕ → ℕ} {v : ℕ → ℤ}

variable {w : ℕ → ℤ} {I : Input}

def halfCost (n : ℕ) := price .div (2*n:ℕ) 2

theorem emit_all {s : Frame 5} (h : Inv n a v n s)
    (hw : ∀ i < n, s.mem i = w i) :
    ∃ y, Exec I writeBack s y (bound n w + halfCost n) ∧ Reading n w n y := by
  let u := s.put 0 0
  let t := u.put 3 2
  have ht : t.reg 2 = ↑(2*n:ℕ) := by simpa [t,u,Frame.put,Function.update] using h.limit
  have ht' : t.reg 3 = 2 := by simp [t,Frame.put]
  have he₁ := Exec.const I s 0 0
  have he₂ := Exec.const I u 3 2
  have he₃ := Exec.binary I t .div 2 2 3 (by rw [ht'];simp)
  have he : evaluateInt .div (2*n:ℕ) 2 = n := by simp [evaluateInt]
  rw [ht,ht',he] at he₃
  have hh : Reading n w 0 (t.put 2 n) := by
    refine ⟨?_,?_,?_,?_,hw⟩
    · simp [t,u,Frame.put,Function.update]
    · simpa [t,u,Frame.put,Function.update] using h.one
    · simp [Frame.put]
    · simpa [t,u,Frame.put] using h.sent
  have hc (i : ℕ) (hi : i ≤ n) (x : Frame 5) (hx : Reading n w i x) :
      (guard.eval x = true ↔ i < n) ∧ guard.cost x ≤ 2*word n + 1 := by
    have hc := counter_test hi hx.loc hx.limit
    have hb := le_word (n := n) (i := n) (by omega)
    exact ⟨hc.1,hc.2.trans (by omega)⟩
  obtain ⟨y,hy,hr⟩ := iterate (I := I) (Reading n w) (bill n w) hc (fun _ hi _ hx =>
    emit_next hi hx) hh
  refine ⟨y,(he₁.seq (he₂.seq (he₃.seq hy))).weaken ?_,hr⟩
  rw [show bits 0 = 1 by rfl,show bits 2 = 3 by rfl]
  simp only [bill,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,bound,
    dataBits,halfCost,Nat.cast_id]
  ring_nf
  omega

def restore : Program := (scatter ▷ writeBack).program

def fuel (n : ℕ) (v w : ℕ → ℤ) := timeBound (scatter ▷ writeBack)
  (bound n v + (bound n w + halfCost n))

theorem reorder (ha : ∀ i < n, a i < n) (hd : ∀ i < n, ∀ j < i, a j ≠ a i)
    (hs : ∀ j < n, ∃ i < n, a i = j ∧ v i = w j) :
    let s := runFor restore (source n a v) (fuel n v w)
    s.status = .halted ∧ result s = (List.range n).map w ∧ s.time ≤ fuel n v w := by
  obtain ⟨x,hx,hi⟩ := store_all (v := v) ha hd
  have he (j : ℕ) (hj : j < n) : x.mem j = w j := by
    obtain ⟨i,hi',ha',hv⟩ := hs j hj
    exact (congrArg x.mem ha'.symm).trans ((hi.saved i hi').trans hv)
  obtain ⟨y,hy,hr⟩ := emit_all (I := source n a v) hi he
  have hh := executes (hx.seq hy)
  dsimp only at hh
  rw [hr.sent,List.reverse_reverse] at hh
  exact hh

end DSA.RAM.Scatter
