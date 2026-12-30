/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ExactRAMReverse

@[expose] public section

namespace DSA.RAM.Exact

open Block Term
open scoped DSA.RAM.Block

variable {B n r q : ℕ} {R : Rows} {m t : Mem} {I : Words}
    {s : Store} {y : Fin n → ℕ}

def output (y : Fin n → ℕ) := List.ofFn (fun i => (y i:ℤ))

def send := pair (E.get (adr (reg 7 + E.lit 1))) (.lit 0) ▷ .atom (.emit (scratch 0))
def writeAll := zero 7 ▷ loop (reg 7) (reg 2) (send ▷ inc 7)
def printCost (n : ℕ) := 1+1+((n+1)*2+n*3)

structure Printing (B : ℕ) (I : Words) (y : Fin n → ℕ) (i : ℕ) (s : Store) : Prop where
  data : ∃ m, Small B m ∧ Ready B I m (reg 7) (reg 2) s ∧ m 7 = i ∧ m 2 = n ∧ Holds y m
  stream : s.out.reverse = (output y).take i

theorem Holds.update (h : Holds y m) (i : ℕ) : Holds y (write m 7 i) := by
  intro j
  rw [write_ne (by unfold bottom;omega),h j]

theorem print_start (hI : Valid B I) (hm : Small B m)
    (hs : Has s m) (ho : s.out = []) (hy : Holds y m) (hn : m 2 = n) :
    ∃ t, Exec (encodeInput I) (zero 7 ▷ pair (reg 7) (reg 2)) s t (2*tick B) ∧ Printing B I y 0 t := by
  obtain ⟨u,hu,ho',hh,hv⟩ := ((lit 0).assign 7 (Nat.zero_le B)) hI hm s hs
  obtain ⟨t,ht,he,hr⟩ := prepare (a := reg 7) (b := reg 2) hI hv hh
    trivial trivial (by decide) (by decide)
  refine ⟨t,(hu.seq ht).weaken ?_,⟨_,hv,hr,write_eq ..,by simp [write,hn],hy.update _⟩,
    by simp [he,ho',ho]⟩
  rw [tick,mul_assoc]
  omega

theorem print_one {i : ℕ} (hI : Valid B I) (hn : n ≤ B)
    (h : Printing B I y i s) (hi : i < n) :
    ∃ t, Exec (encodeInput I) ((send ▷ inc 7) ▷ pair (reg 7) (reg 2)) s t (3*tick B) ∧
      Printing B I y (i+1) t := by
  obtain ⟨m,hm,hr,he,hc,hy⟩ := h.data
  have ha := ((register (B := B) (I := I) he).add (lit 1)).bottom_term.get (hy ⟨i,hi⟩)
  obtain ⟨t,ht,ho,hp⟩ := prepare hI hm hr.has ha.1 (lit 0).1 (by decide) (by decide)
  have hh := Exec.emit (encodeInput I) t (scratch 0)
  rw [hp.left,ha.2] at hh
  have hu : Has (t.send (y ⟨i,hi⟩)) m := hp.has
  have hstep := bump (I := I) he (hi.trans_le hn)
  obtain ⟨u,hu',hou,hmu,hu''⟩ := hstep hI hm _ hu
  obtain ⟨v,hv,hov,hr'⟩ := prepare (a := reg 7) (b := reg 2) hI hu'' hmu
    trivial trivial (by decide) (by decide)
  refine ⟨v,(((ht.seq hh).seq hu').seq hv).weaken ?_,
    ⟨_,hu'',hr',write_eq ..,by simp [write,hc],hy.update _⟩,?_⟩
  · have hh' := hp.left_bits
    rw [ha.2] at hh'
    have := tick_bound B
    simp only [tick,mul_assoc]
    omega
  · have hl : i < (output y).length := by simpa [output]
    rw [hov,hou,Frame.send,List.take_succ_eq_append_getElem hl]
    simp [ho,h.stream,output]

theorem print_run (hI : Valid B I) (hm : Small B m) (hs : Has s m)
    (ho : s.out = []) (hy : Holds y m) (hn : m 2 = n) :
    ∃ t, Exec (encodeInput I) writeAll s t (printCost n*tick B) ∧ t.out.reverse = output y := by
  obtain ⟨u,hu,hs'⟩ := print_start hI hm hs ho hy hn
  have ht (i : ℕ) (_ : i ≤ n) (v : Store) (hv : Printing B I y i v) :
      ((test .less).eval v = true ↔ i < n) ∧ (test .less).cost v ≤ tick B := by
    obtain ⟨w,_,hr,he,hc,_⟩ := hv.data
    have := hr.cost .less
    exact ⟨hr.less.trans (by change w 7 < w 2 ↔ _;rw [he,hc]),by omega⟩
  have hb (i : ℕ) (hi : i < n) (v : Store) (hv : Printing B I y i v) :=
    print_one hI (hn ▸ hm 2) hv hi
  obtain ⟨v,hv,hv'⟩ := Block.iterate (Printing B I y) (fun _ => 3*tick B) ht hb hs'
  have hc : ∀ {a b d : Cmd} {s u v : Store} {x z : ℕ},
      Exec (encodeInput I) (a ▷ b) s u x → Exec (encodeInput I) d u v z →
        Exec (encodeInput I) (a ▷ b ▷ d) s v (x+z) := by
    intro a b d s u v x z hh hg
    generalize he : (a ▷ b) = f at hh
    induction hh with
    | seq hu hv => cases he;rw [add_assoc];exact hu.seq (hv.seq hg)
    | weaken _ hl ih => exact (ih hg he).weaken (by omega)
    | _ => cases he
  refine ⟨v,(hc hu hv).weaken ?_,?_⟩
  · simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,printCost]
    have := Nat.mul_le_mul_left (n+1) (show 1 ≤ tick B by
      have := tick_bound B;rw [tick,mul_assoc];omega)
    nlinarith
  · rw [hv'.stream,List.take_of_length_le (by simp [output])]

end DSA.RAM.Exact
