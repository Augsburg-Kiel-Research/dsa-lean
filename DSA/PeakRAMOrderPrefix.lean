/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.HeightRAMTime

@[expose] public section

namespace DSA.RAM.Height
open Block
open scoped DSA.RAM.Block

/-! Produce two words n and ⌈1/ε⌉ from the original rational
height stream. The record count is obtained from the input size. -/

variable {n : ℕ} {ε : ℚ}

def prefixCode : Code :=
  start ▷ .atom (.intBinary .sub 2 2 3) ▷ .atom (.intBinary .div 2 2 3) ▷
  .atom (.emit 2) ▷ .atom (.emit 6)

theorem sub_count (n : ℕ) : evaluateInt .sub ↑(2*n+2:ℕ) 2 = ↑(2*n:ℕ) := by
  simp [evaluateInt]

theorem div_count (n : ℕ) : evaluateInt .div ↑(2*n:ℕ) 2 = ↑n := by
  change (↑(2*n:ℕ):ℤ) / 2 = ↑n
  omega

theorem prefix_charge (X : Instance (Fin n)) (ε : ℚ) :
    price .sub ↑(2*n+2:ℕ) 2+1 + (price .div ↑(2*n:ℕ) 2+1 +
      (2*bits n+1 + (2*bits (d ε)+1))) ≤ fee (2*W X ε) := by
  have hh := fits' (X := X) (ε := ε) (i := 2*n+2) le_rfl
  have hg := fits' (X := X) (ε := ε) (i := 2*n) (by omega)
  have hc := fits' (X := X) (ε := ε) (i := n) (by omega)
  have hd := wide_acc X ε
  have hw := capacity X ε
  have ht : bits 2 = 3 := rfl
  have hs : price .sub ↑(2*n+2:ℕ) 2 ≤ 3*W X ε := by
    change bits _ + bits _ + bits (evaluateInt .sub _ _) ≤ _
    rw [sub_count]
    omega
  have hv : price .div ↑(2*n:ℕ) 2 ≤ fee (W X ε) := by
    let a := bits (2*n:ℕ)+bits 2+bits (evaluateInt .div ↑(2*n:ℕ) 2)
    have ha : a ≤ 3*W X ε := by unfold a;rw [div_count];omega
    exact Nat.mul_le_mul (show a ≤ 100*W X ε by omega)
      (Nat.pow_le_pow_left (Nat.succ_le_succ (log_mono ha)) _)
  rw [two_mul (W X ε)]
  apply le_trans _ (fee_add _ _)
  have := linear (W X ε)
  omega

theorem prefix_exec (X : Instance (Fin n)) (he : 0 < ε) :
    ∃ t, Exec (input X ε) prefixCode {} t (fee (amount (N X ε) (W X ε))) ∧
      t.out.reverse = [↑n,↑(d ε)] := by
  let I := input X ε
  obtain ⟨s,hs,h⟩ := start_spec X he
  let u := s.put 2 ↑(2*n:ℕ)
  let v := u.put 2 ↑n
  have ha := Exec.binary I s .sub 2 2 3 (by simp)
  have hu : u.reg 3 = 2 := by simp [u,Frame.put,h.cursor]
  have hb := Exec.binary I u .div 2 2 3 (by simp [hu])
  have hc := Exec.emit I v 2
  have hd := Exec.emit I (v.send ↑n) 6
  rw [h.limit,h.cursor,sub_count] at ha
  rw [hu,show u.reg 2 = ↑(2*n:ℕ) by simp [u,Frame.put],div_count] at hb
  rw [show v.reg 2 = ↑n by simp [v,Frame.put]] at hc
  rw [show (v.send ↑n).reg 6 = ↑(d ε) by simp [v,u,Frame.put,Frame.send,h.accuracy]] at hd
  refine ⟨_,(hs.seq (ha.seq (hb.seq (hc.seq hd)))).weaken ?_,?_⟩
  · apply (Nat.add_le_add_left (prefix_charge X ε) _).trans
    apply (fee_add _ _).trans
    apply fee_mono
    have := sufficient X ε
    omega
  simp [v,u,Frame.put,Frame.send,h.sent]

def prefixTime (L k : ℕ) :=
  (28800*penalty prefixCode.program + 1) * (L+1) * (measure L k)^3

theorem prefix_run (X : Instance (Fin n)) (he : 0 < ε) :
    let T := prefixTime (N X ε) (d ε)
    let s := runFor prefixCode.program (input X ε) T
    s.status = .halted ∧ s.time ≤ T ∧ result s = [↑n,↑(d ε)] := by
  obtain ⟨t,ht,ho⟩ := prefix_exec X he
  obtain ⟨hh,hr,hf⟩ := executes ht
  let L := N X ε
  let k := measure L (d ε)
  let p := penalty prefixCode.program
  have hk : 0 < k := by unfold k measure;omega
  have hL : 0 < L := by unfold L;have := room X ε;omega
  have hw : 0 < W X ε := by have := capacity X ε;omega
  have hd := data_log hL hw (word_bound he X)
  have hb : fee (amount L (W X ε)) ≤ 28800*(L+1)*k^3 := by
    calc
      _ ≤ 100*(32*(L+1)*k)*(3*k)^2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (word_bound he X)))
          (Nat.pow_le_pow_left hd _)
      _ = _ := by ring
  have hg : timeBound prefixCode (fee (amount L (W X ε))) ≤ prefixTime L (d ε) := by
    change _*p+1 ≤ (28800*p+1)*(L+1)*k^3
    have := Nat.mul_le_mul_right p hb
    have hp : 1 ≤ (L+1)*k^3 := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hk)
    linarith
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hg
  have hu : runFor prefixCode.program (input X ε) (prefixTime L (d ε)) =
      runFor prefixCode.program (input X ε) (timeBound prefixCode (fee (amount L (W X ε)))) := by
    rw [hj,runFor,run_add]
    exact run_absorbed _ _ (by change (runFor _ _ _).status ≠ _;rw [hh];decide) _
  dsimp only
  unfold L at hu
  rw [hu]
  exact ⟨hh,hf.trans hg,hr.trans ho⟩

end DSA.RAM.Height
