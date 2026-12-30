/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMRestore
public import DSA.GroupArea
@[expose] public section

namespace DSA.RAM.Peak.Nominal
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

/-! A sequence of vector emissions may read directly from the
grouping workspace. Only the printer's index at cell 7 is changed. -/

variable {B x z n i : ℕ} {a b : E} {I : Words} {m t : Mem} {c d : Cmd}
    {s : Store} {xs ys : List ℤ} {y : Fin n → ℕ}

def Emits (B : ℕ) (I : Words) (c : Cmd) (m t : Mem) (xs : List ℤ) (x : ℕ) :=
  Valid B I → Small B m → ∀ s, Has s m →
    ∃ r, Exec (encodeInput I) c s r (x*tick B) ∧ r.out.reverse = s.out.reverse ++ xs ∧
      Has r t ∧ Small B t

theorem Emits.seq {u : Mem} (h : Emits B I c m t xs x) (g : Emits B I d t u ys z) :
    Emits B I (c ▷ d) m u (xs++ys) (x+z) := by
  intro hi hm s hs
  obtain ⟨r,hr,ho,hv,ht⟩ := h hi hm s hs
  obtain ⟨w,hw,hp,hg⟩ := g hi ht r hv
  rw [add_mul]
  exact ⟨w,hr.seq hw,by rw [hp,ho,List.append_assoc],hg⟩

theorem lead {u : Mem} (h : Runs B I c m t x) (g : Emits B I d t u ys z) :
    Emits B I (c ▷ d) m u ys (x+z) := by
  intro hi hm s hs
  obtain ⟨r,hr,ho,hv,ht⟩ := h hi hm s hs
  obtain ⟨w,hw,hp,hg⟩ := g hi ht r hv
  rw [add_mul]
  exact ⟨w,hr.seq hw,by rw [hp,ho],hg⟩

def emit (a : E) := pair a (.lit 0) ▷ .atom (.emit (scratch 0))

theorem emit_one (ht : Term B I m a x) (ha : Fit a := by decide) :
    Emits B I (emit a) m m [↑x] 1 := by
  intro hi hm s hs
  obtain ⟨u,hu,ho,hr⟩ := prepare hi hm hs ht.1 (lit 0).1 ha (by decide)
  have he := Exec.emit (encodeInput I) u (scratch 0)
  rw [hr.left,ht.2] at he
  refine ⟨_,(hu.seq he).weaken ?_,by simp [Frame.send,ho],hr.has,hm⟩
  have hh := hr.left_bits
  rw [ht.2] at hh
  have := tick_bound B
  rw [one_mul,tick,mul_assoc]
  omega

def emitMany (b a : E) :=
  zero 7 ▷ loop (reg 7) b (emit a ▷ inc 7)

def Cursor (m : Mem) (i : ℕ) (t : Mem) := t 7 = i ∧ ∀ j, j ≠ 7 → t j = m j

theorem cursor (m : Mem) (i : ℕ) : Cursor m i (write m 7 i) :=
  ⟨write_eq ..,fun _ h => write_ne h _ _⟩

def WithPrefix (B : ℕ) (I : Words) (m : Mem) (b : E) (xs ys : List ℤ) (i : ℕ) (s : Store) :=
  Small B (write m 7 i) ∧ Ready B I (write m 7 i) (reg 7) b s ∧
    s.out.reverse = xs ++ ys.take i

theorem output_step (hI : Valid B I) (hn : n ≤ B) (hi : i < n)
    (hx : Term B I (write m 7 i) a (y ⟨i,hi⟩))
    (hb : Term B I (write m 7 (i+1)) b n)
    (h : WithPrefix B I m b xs (output y) i s)
    (fa : Fit a) (fb : Fit b) :
    ∃ r, Exec (encodeInput I) ((emit a ▷ inc 7) ▷ pair (reg 7) b) s r (3*tick B) ∧
      WithPrefix B I m b xs (output y) (i+1) r := by
  obtain ⟨hm,hr,ho⟩ := h
  obtain ⟨u,hu,hou,hmu,hsu⟩ := emit_one hx fa hI hm s hr.has
  obtain ⟨v,hv,hov,hmv,hsv⟩ :=
    bump (write_eq m 7 i) (hi.trans_le hn) (by decide) (by decide) hI hsu u hmu
  have hw : write (write m 7 i) 7 (i+1) = write m 7 (i+1) := by simp [write]
  rw [hw] at hmv hsv
  obtain ⟨w,hw',how,hrw⟩ := prepare (a := reg 7) hI hsv hmv trivial hb.1 (by decide) fb
  refine ⟨_,((hu.seq hv).seq hw').weaken ?_,hsv,hrw,?_⟩
  · rw [tick,mul_assoc];omega
  have hl : i < (output y).length := by simpa [output]
  rw [how,hov,hou,ho,List.take_succ_eq_append_getElem hl]
  simp [output]

end DSA.RAM.Peak.Nominal
