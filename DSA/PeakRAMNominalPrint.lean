/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMNominalEmit

@[expose] public section

namespace DSA.RAM.Peak.Nominal
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

variable {B x z n i : ℕ} {a b : E} {I : Words} {m t : Mem} {c d : Cmd}
    {s : Store} {xs ys : List ℤ} {y : Fin n → ℕ}

theorem print_fee (n B : ℕ) :
    1*tick B + (2*(Exact.limit*Exact.unit B) +
      ((n+1)*(tick B+1) + ∑ _j ∈ Finset.range n, 3*tick B)) ≤ printCost n*tick B := by
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,printCost,tick,mul_assoc]
  have h := tick_bound B
  have := Nat.mul_le_mul_left n h
  linarith

theorem emit_many (hn : n ≤ B)
    (hb : ∀ i, Term B I (write m 7 i) b n)
    (ha : ∀ i : Fin n, Term B I (write m 7 i.val) a (y i))
    (fa : Fit a := by decide) (fb : Fit b := by decide) :
    Emits B I (emitMany b a) m (write m 7 n) (output y) (printCost n) := by
  intro hi hm s hs
  obtain ⟨u,hu,ho',hh,hv⟩ := ((lit 0).assign 7 (Nat.zero_le B)) hi hm s hs
  obtain ⟨t,ht,he,hr⟩ := prepare (a := reg 7) hi hv hh trivial (hb 0).1 (by decide) fb
  let P := WithPrefix B I m b s.out.reverse (output y)
  have init : P 0 t := ⟨hv,hr,by simp [he,ho']⟩
  have hc (i : ℕ) (_ : i ≤ n) (v : Store) (h : P i v) :
      ((test .less).eval v = true ↔ i < n) ∧ (test .less).cost v ≤ tick B := by
    have := h.2.1.cost .less
    refine ⟨h.2.1.less.trans ?_,by omega⟩
    rw [(hb i).2, (register (B := B) (I := I) (write_eq m 7 i)).2]
  have hg (i : ℕ) (h : i < n) (v : Store) (h' : P i v) :=
    output_step hi hn h (ha ⟨i,h⟩) (hb _) h' fa fb
  obtain ⟨v,hv,hv'⟩ := Block.iterate P (fun _ => 3*tick B) hc hg init
  have hh := hu.seq (ht.seq hv)
  refine ⟨v,hh.weaken (print_fee n B),?_,hv'.2.1.has,hv'.1⟩
  rw [hv'.2.2,List.take_of_length_le (by simp [output])]

def Same (m t : Mem) := ∀ j, j ≠ 7 → t j = m j

def Prints (B : ℕ) (I : Words) (c : Cmd) (m : Mem) (xs : List ℤ) (x : ℕ) :=
  ∀ t, Same m t → ∃ u, Emits B I c t u xs x ∧ Same m u

theorem Prints.seq (h : Prints B I c m xs x) (g : Prints B I d m ys z) :
    Prints B I (c ▷ d) m (xs++ys) (x+z) := by
  intro t ht
  obtain ⟨u,hu,hv⟩ := h t ht
  obtain ⟨_,hr,hs⟩ := g u hv
  exact ⟨_,hu.seq hr,hs⟩

theorem print_one (h : ∀ t, Same m t → Term B I t a x) (fa : Fit a := by decide) :
    Prints B I (emit a) m [↑x] 1 := fun t ht => ⟨t,emit_one (h _ ht) fa,ht⟩

theorem print_many (hn : n ≤ B) (hb : ∀ t, Same m t → Term B I t b n)
    (ha : ∀ t, Same m t → ∀ i : Fin n, t 7 = i.val → Term B I t a (y i))
    (fa : Fit a := by decide) (fb : Fit b := by decide) :
    Prints B I (emitMany b a) m (output y) (printCost n) := by
  intro t ht
  have hw (i : ℕ) : Same m (write t 7 i) :=
    fun j hj => (write_ne hj _ _).trans (ht j hj)
  exact ⟨_,emit_many hn (fun i => hb _ (hw i))
    (fun i => ha _ (hw _) _ (write_eq ..)) fa fb,hw _⟩

end DSA.RAM.Peak.Nominal
