/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMPaddingSize

@[expose] public section

namespace DSA.RAM.Sorting.Padding
open Block Network Finset
open scoped DSA.RAM.Block

variable {I : Input} {s t : Store} {n i j l L : ℕ} {v : Key}


def zeros : Cmd := .loop ⟨.less,4,3⟩
  (.atom (.emit 0) ▷ .atom (.emit 1) ▷ .atom (.intBinary .add 4 4 1))

theorem zeros_spec (h : Writing v n 0 s) (I : Input) :
    ∃ t, Exec I zeros s t ((n+1)*(5*cap n+14)) ∧ Writing v n (padded n-1-n) t := by
  let k := padded n-1-n
  have hn := pad_lt n
  have hu := pad_le n
  suffices hh : ∃ t, Exec I zeros s t
      ((k+1)*(2*cap n+1+1)+∑ _i ∈ range k, (3*cap n+12)) ∧ Writing v n k t by
    obtain ⟨t,ht,hr⟩ := hh
    refine ⟨_,ht.weaken ?_,hr⟩
    rw [sum_const,card_range,smul_eq_mul]
    have hk : k ≤ n := by unfold k;omega
    calc
      _ ≤ (n+1)*(2*cap n+1+1)+(n+1)*(3*cap n+12) := by gcongr;omega
      _ = _ := by ring
  apply iterate (Writing v n) _ _ _ h
  · intro i hi x hx
    have hh := counter_test (by unfold k at hi;omega : n+i ≤ padded n-1) hx.index hx.limit
    have := short (n := n) (i := padded n-1) (by omega)
    exact ⟨hh.1.trans (by unfold k;omega),hh.2.trans (by omega)⟩
  · intro i hi x hx
    unfold k at hi
    let a := x.send 0
    let b := a.send 1
    have ha := Exec.emit I x 0
    rw [hx.zero] at ha
    have hb := Exec.emit I a 1
    rw [show a.reg 1 = 1 from hx.one] at hb
    have hc := Exec.binary I b .add 4 4 1 (by simp)
    rw [show b.reg 4 = ↑(n+i:ℕ) from hx.index,show b.reg 1 = 1 from hx.one,
      show evaluateInt .add (n+i:ℕ) 1 = ↑(n+(i+1):ℕ) by simp [evaluateInt,add_assoc]] at hc
    refine ⟨_, (ha.seq (hb.seq hc)).weaken ?_,?_⟩
    · have := short (n := n) (i := n+i) (by omega)
      have := short (n := n) (i := n+i+1) (by omega)
      simp only [price,evaluateInt,← show ((1:ℕ):ℤ) = 1 from rfl,← Nat.cast_add]
      have := short (n := n) (i := 1) (by omega)
      have := show bits 0 = 1 from rfl
      have := show bits ((1:ℕ):ℤ) = 2 from rfl
      omega
    · constructor <;> simp [b,a,Frame.send,Frame.put,Function.update,hx.zero,hx.one,
          hx.limit,hx.count,hx.output,← Nat.add_assoc]
      rw [prefix_succ _ _ (by omega),show keys v n (n+i) = 0 by
        simp [keys,pad,show n+i+1 ≠ padded n by omega]]
      simp

def finalPair : Cmd := .atom (.emit 6) ▷ .atom (.emit 1)

theorem final_spec (h : Writing v n (padded n-1-n) s) (I : Input) :
    ∃ t, Exec I finalPair s t (2*cap n+6) ∧ t.out.reverse = (data v n).toList := by
  have hn := pad_lt n
  have ha := Exec.emit I s 6
  rw [h.count] at ha
  have hb := Exec.emit I (s.send n) 1
  rw [show (s.send n).reg 1 = 1 from h.one] at hb
  refine ⟨_,(ha.seq hb).weaken ?_,?_⟩
  · rw [show bits 1 = 2 from rfl]
    have := short (n := n) (i := n) (by omega)
    omega
  · have hs := prefix_succ v n (by omega : padded n-1 < padded n)
    rw [show keys v n (padded n-1) = ↑n by
          simp [keys,pad,show ¬padded n-1<n by omega,show padded n-1+1=padded n by omega],
        show padded n-1+1=padded n by omega] at hs
    have he : prefixWords v n (padded n) = (data v n).toList := by
      unfold prefixWords
      apply List.take_of_length_le
      simp [data,input]
    rw [he,Rat.num_natCast,Rat.den_natCast] at hs
    simpa [Frame.send,h.output,show n+(padded n-1-n) = padded n-1 by omega] using hs.symm

def block := setup ▷ copy ▷ sizes ▷ zeros ▷ finalPair
def program := block.program
def time (L : ℕ) := timeBound block (1000*(L+1)*((L+1).log2+2)^3)

theorem estimate (hl : 2*n ≤ L) :
    (bits (2*n:ℕ)+13) + (((2*n+1)*(6*cap n+10)+4*L) +
    ((divideCost n + 12*cap n + 5) + ((n+1)*(5*cap n+14)+(2*cap n+6)))) ≤
      1000*(L+1)*((L+1).log2+2)^3 := by
  let w := (L+1).log2+2
  obtain ⟨hc,hd,_⟩ := bill_estimate (by omega : n < L+1) (by omega : L ≤ L+1) (rfl : w = _)
  have := (short (n := n) (i := 2*n) (by omega)).trans hc
  change _ ≤ 1000*(L+1)*w^3
  calc
    _ ≤ 2*w+13 + (((L+1)*(6*(2*w)+10)+4*L) +
      ((100*w^3+12*(2*w)+5)+((L+1)*(5*(2*w)+14)+(2*(2*w)+6)))) := by gcongr; omega
    _ ≤ _ := by
      obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (by unfold w;omega : 1 ≤ w)
      rw [ha]
      ring_nf
      omega

theorem spec (v : Key) (n : ℕ) :
    let s := runFor program (input v n) (time (inputLength (input v n)))
    s.status = .halted ∧ s.time ≤ time (inputLength (input v n)) ∧ result s = (data v n).toList := by
  obtain ⟨a,ha,hr⟩ := setup_spec (input v n)
  obtain ⟨b,hb,hb'⟩ := copy_spec hr (packed v n).size
  obtain ⟨c,hc,hc'⟩ := sizes_spec hb'
  obtain ⟨d,hd,hd'⟩ := zeros_spec hc' (input v n)
  obtain ⟨e,he,he'⟩ := final_spec hd' (input v n)
  rw [(packed v n).size] at ha
  have hl := Height.words_le (input v n)
  rw [(packed v n).size] at hl
  obtain ⟨hp,ho,ht⟩ := executes ((ha.seq (hb.seq (hc.seq (hd.seq he)))).weaken (estimate hl))
  exact ⟨hp,ht,ho.trans he'⟩

end DSA.RAM.Sorting.Padding
