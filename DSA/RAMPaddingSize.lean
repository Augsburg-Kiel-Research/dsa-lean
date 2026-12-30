/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMPaddingCopy

@[expose] public section

namespace DSA.RAM.Sorting.Padding
open Block Network Finset
open scoped DSA.RAM.Block

variable {I : Input} {s t : Store} {n i j l L : ℕ} {v : Key}

/-- Compute the number of zero records and retain the length for the last record. -/
def sizes : Cmd := .atom (.intBinary .div 6 3 2) ▷ .atom (.bitLength 5 6) ▷
  .atom (.intBinary .shl 3 1 5) ▷ .atom (.intBinary .sub 3 3 1) ▷ .atom (.intMove 4 6)

def prefixWords (v : Key) (n i : ℕ) := (data v n).toList.take (2*i)

theorem prefix_eq (v : Key) (n : ℕ) : prefixWords v n n = (input v n).toList := by
  have hn := pad_lt n
  apply List.ext_getElem
  · simp [prefixWords,data,input];omega
  · intro j hj hj'
    have h : j/2 < n := by simp [input] at hj';omega
    simp [prefixWords,data,input,keys,pad,h]

theorem prefix_succ (v : Key) (n : ℕ) (hi : i < padded n) :
    prefixWords v n (i+1) =
      prefixWords v n i ++ [(keys v n i).num,((keys v n i).den:ℤ)] := by
  have hs : (data v n).size = 2*padded n := (packed _ _).size
  have hl : (data v n).toList.length = 2*padded n := by simpa using hs
  unfold prefixWords
  rw [show 2*(i+1) = 2*i+1+1 by omega,
    List.take_succ_eq_append_getElem (by omega : 2*i+1 < (data v n).toList.length),
    List.take_succ_eq_append_getElem (by omega : 2*i < (data v n).toList.length)]
  simp only [Array.getElem_toList,data,(packed _ _).num,(packed _ _).den,List.append_assoc,
    List.singleton_append]

structure Writing (v : Key) (n i : ℕ) (s : Store) : Prop where
  zero : s.reg 0 = 0
  one : s.reg 1 = 1
  limit : s.reg 3 = ↑(padded n-1:ℕ)
  index : s.reg 4 = ↑(n+i:ℕ)
  count : s.reg 6 = n
  output : s.out.reverse = prefixWords v n (n+i)

theorem sizes_spec (h : Reading (input v n) (input v n).size s) :
    ∃ t, Exec (input v n) sizes s t (divideCost n + 12*cap n + 5) ∧ Writing v n 0 t := by
  let J := input v n
  have hn := pad_lt n
  have hu := pad_le n
  let a := s.put 6 n
  let b := a.put 5 n.size
  let c := b.put 3 (padded n)
  let d := c.put 3 (padded n-1:ℕ)
  have ha := Exec.binary J s .div 6 3 2 (by simp [h.two])
  rw [h.two,h.count,(packed v n).size,show evaluateInt .div (2*n:ℕ) 2 = ↑n from halved _] at ha
  have hb := Exec.size J a 5 6
  rw [show a.reg 6 = ↑n by simp [a,Frame.put],Int.natAbs_natCast] at hb
  have hc := Exec.binary J b .shl 3 1 5 (by simp)
  have hsh : evaluateInt .shl 1 n.size = ↑(padded n) := by simp [evaluateInt,padded]
  rw [show b.reg 1 = 1 by simp [b,a,Frame.put,Function.update,h.one],
      show b.reg 5 = ↑n.size by simp [b,Frame.put],hsh] at hc
  have hd := Exec.binary J c .sub 3 3 1 (by simp)
  have hsu : evaluateInt .sub (padded n) 1 = ↑(padded n-1:ℕ) := by simp only [evaluateInt];omega
  rw [show c.reg 1 = 1 by simp [c,b,a,Frame.put,Function.update,h.one],
      show c.reg 3 = ↑(padded n) by simp [c,Frame.put],hsu] at hd
  have he := Exec.move J d 4 6
  rw [show d.reg 6 = ↑n by simp [d,c,b,a,Frame.put,Function.update]] at he
  refine ⟨_,(ha.seq (hb.seq (hc.seq (hd.seq he)))).weaken ?_,?_⟩
  · have := halve_cost (n := n) (d := n) le_rfl
    have := short (n := n) (i := n) (by omega)
    have := short (n := n) (i := n.size) (by have := Nat.size_le_self n;omega)
    have := short (n := n) (i := padded n) (by omega)
    have := short (n := n) (i := padded n-1) (by omega)
    have : bits 1 ≤ cap n := short (i := 1) (by omega)
    simp only [price,hsh,hsu] at *
    omega
  · constructor <;> simp [a,b,c,d,Frame.put,Function.update,h.zero,h.one,h.output,prefix_eq]

end DSA.RAM.Sorting.Padding
