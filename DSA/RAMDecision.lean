/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMResidue

@[expose] public section

namespace DSA.RAM.Sorting
open Block Network
open scoped DSA.RAM.Block

variable {I : Input} {s t : Store} {n i j l L : ℕ} {v : Key}

variable {a h d c : ℕ}

def decidePair (go : Cmd) : Cmd :=
  .cond ⟨.equal,4,5⟩ (.cond ⟨.less,11,5⟩ go .skip)
    (.cond ⟨.lessEqual,5,11⟩ (.cond ⟨.less,12,13⟩ go .skip) .skip)

theorem decide_spec (hc : Control s n h d a) (hs : Checked s a h d) (ha : a < n)
    (hd : d ≤ n) (hh : h ≤ n) {go : Cmd}
    (hx : Exec I (if Left h d a then go else .skip) s t c) :
    Exec I (decidePair go) s t (c+6*(cap n+1)) := by
  have ht : (Test.mk .equal 4 5).eval s = decide (d = h) := by
    simp [Test.eval,compareInt,hc.half,hc.stride,eq_comm]
  have hx₁ : (Test.mk .less 11 5).eval s = decide (a%(2*d) < d) := by
    simp only [Int.ofNat_lt,Test.eval,compareInt,hc.stride,hs.rd]
  have hx₂ : (Test.mk .lessEqual 5 11).eval s = decide (d ≤ a%(2*d)) := by
    simp only [Int.ofNat_le,Test.eval,compareInt,hc.stride,hs.rd]
  have hx₃ : (Test.mk .less 12 13).eval s = decide (a%(2*h)+d < 2*h) := by
    simp only [Int.ofNat_lt,Test.eval,compareInt,hs.rh,hs.twice]
  have hh₁ := Nat.mod_le a (2*d)
  have hh₂ := Nat.mod_le a (2*h)
  have := short (n := n) (i := h) (by omega)
  have := short (n := n) (i := d) (by omega)
  have := short (n := n) (i := a%(2*d)) (by omega)
  have := short (n := n) (i := a%(2*h)+d) (by omega)
  have := short (n := n) (i := 2*h) (by omega)
  unfold decidePair
  by_cases he : d = h
  · have eq : Left h d a ↔ a%(2*d) < d := by rw [Left,ite_eq_left he]
    simp only [eq] at hx
    by_cases hm : a%(2*d) < d
    · rw [ite_eq_left hm] at hx
      refine Exec.weaken (.yes (by rw [ht];exact decide_eq_true he)
        (.yes (by rw [hx₁];exact decide_eq_true hm) hx)) ?_
      simp only [Test.cost,hc.half,hc.stride,hs.rd]
      omega
    · rw [ite_eq_right hm] at hx
      refine Exec.weaken (.yes (by rw [ht];exact decide_eq_true he)
        (.no (by rw [hx₁];exact decide_eq_false hm) hx)) ?_
      simp only [Test.cost,hc.half,hc.stride,hs.rd]
      omega
  · have eq : Left h d a ↔ d ≤ a%(2*d) ∧ a%(2*h)+d < 2*h := by rw [Left,ite_eq_right he]
    simp only [eq] at hx
    by_cases hm : d ≤ a%(2*d)
    · by_cases hr : a%(2*h)+d < 2*h
      · rw [ite_eq_left ⟨hm,hr⟩] at hx
        refine Exec.weaken (.no (by rw [ht];exact decide_eq_false he)
          (.yes (by rw [hx₂];exact decide_eq_true hm)
            (.yes (by rw [hx₃];exact decide_eq_true hr) hx))) ?_
        simp only [Test.cost,hc.half,hc.stride,hs.rd,hs.rh,hs.twice]
        omega
      · rw [ite_eq_right (fun h => hr h.2)] at hx
        refine Exec.weaken (.no (by rw [ht];exact decide_eq_false he)
          (.yes (by rw [hx₂];exact decide_eq_true hm)
            (.no (by rw [hx₃];exact decide_eq_false hr) hx))) ?_
        simp only [Test.cost,hc.half,hc.stride,hs.rd,hs.rh,hs.twice]
        omega
    · rw [ite_eq_right (fun h => hm h.1)] at hx
      refine Exec.weaken (.no (by rw [ht];exact decide_eq_false he)
        (.no (by rw [hx₂];exact decide_eq_false hm) hx)) ?_
      simp only [Test.cost,hc.half,hc.stride,hs.rd]
      omega

end DSA.RAM.Sorting
