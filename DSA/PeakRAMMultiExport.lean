/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxMultiStorage

@[expose] public section

namespace DSA.RAM.UnitHeap.Multi
open Exact Exact.Term
open scoped DSA.RAM.Block

/-! Encode a whole group row and a fractional height inside it with one
common denominator per job. The original coloring array is retained
until the new vector has been completely written. -/

variable {B W i j : ℕ} {D : Data B W} {P : Pool W} {m : Mem} {row : ℕ → ℕ}

namespace ExportRows

def num (D : Data B W) (P : Pool W) (row : ℕ → ℕ) (i : ℕ) :=
  2*D.p*D.M*(row (P.host i)*P.den i+P.num i)

def den (D : Data B W) (P : Pool W) (i : ℕ) := D.s*P.den i

theorem member (D : Data B W) (hi : i < D.n) : i ∈ D.past (4*D.p) := by
  rw [D.past_full];exact List.mem_range.mpr hi

theorem code (h : Done D (4*D.p) P) (row : ℕ → ℕ) (hi : i < D.n) :
    0 < den D P i ∧ Grouping.Code (den D P i)
      (above D.L P.host row (P.addr D.L) i) (num D P row i) := by
  have hd := (h.denom i (member D hi)).1
  have hs := D.positive
  refine ⟨Nat.mul_pos hs hd,?_⟩
  unfold Grouping.Code den num above Pool.addr Data.L Box.block Data.H
  push_cast
  field_simp

theorem numerals (hb : Bounds D) (h : Done D (4*D.p) P)
    (hc : Coloring P.deck.X P.deck.size row) (hi : i < D.n) :
    num D P row i ≤ B ∧ den D P i ≤ B := by
  have hm := member D hi
  have hn := h.size
  rw [D.past_full,List.length_range] at hn
  have hr := (hc.bound _ (h.toSound.index hm)).le.trans hn
  have hd := (h.denom i hm).2
  exact ⟨(Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul hr hd)
    ((h.toSound.num hm).trans hd))).trans hb.numerator,
    (Nat.mul_le_mul_left _ hd).trans hb.resultDen⟩

theorem len (f g : ℕ → ℕ) (xs : List ℕ) : (encode f g xs).length = 3*xs.length := by
  induction xs with
  | nil => simp [encode]
  | cons x xs ih =>
    change (encode f g xs).length + 3 = 3*(xs.length+1)
    omega

theorem at_row (f g : ℕ → ℕ) {xs : List ℕ} (hi : i < xs.length) (hj : j < 3) :
    (encode f g xs)[3*i+j]'(by rw [len];omega) =
    [xs[i],f xs[i],g xs[i]][j]'hj := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl|rfl|rfl <;> rfl
    | succ i =>
      have he : i < xs.length := by simpa using hi
      have hh := ih he
      simp only [show 3*(i+1)+j = 3*i+j+3 by omega,encode,List.flatMap_cons,
        List.cons_append,List.nil_append,List.getElem_cons_succ]
      exact hh

def recipe : Recipe :=
  ⟨E.lit 3 * reg 193,fun e =>
    let k := e / E.lit 3
    let j := e % E.lit 3
    let r := entry 224 (entry 212 k)
    let a := entry 213 k
    let b := entry 214 k
    .less j (E.lit 1) (.val k)
      (.less j (E.lit 2) (.val (E.lit 2 * reg 194 * reg 195 * (r*b+a))) (.val (reg 222*b)))⟩

theorem describes (hb : Bounds D) (a : Ready D m) (g : Global D P m)
    (h : Done D (4*D.p) P) (hc : Coloring P.deck.X P.deck.size row)
    (r : Vector m 224 (fields P.deck.size row)) (I : Words) :
    Describes B I m recipe (encode (num D P row) (den D P) (List.range D.n)) := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,hj⟩ := List.mem_flatMap.mp hj
    have hh := List.mem_range.mp hi
    have hx := numerals hb h hc hh
    have := hb.nb
    simp at hj
    omega
  · intro t ht
    rw [len,List.length_range]
    exact (lit 3).mul (register (ht.reg a.count))
  intro i hi t ht e he
  have hi' : i < 3*D.n := by simpa [len] using hi
  have hk : i/3 < D.n := by omega
  have hx := he.div (lit 3) (by decide)
  have hy := he.mod (lit 3) (by decide)
  have hu := at_row (num D P row) (den D P) (xs := List.range D.n) (i := i/3) (j := i%3)
    (by simpa using hk) (by omega)
  simp only [show 3*(i/3)+i%3 = i by omega,List.getElem_range] at hu
  rw [hu]
  by_cases hj : i%3 < 1
  · simp only [show i%3 = 0 by omega]
    exact .yes hy (lit 1) hj (.val hx)
  have hv := (ht.vector g.den).field hx hk
  by_cases hj' : i%3 < 2
  · simp only [show i%3 = 1 by omega]
    have hn := (ht.vector g.num).field hx hk
    have hr := (ht.vector r).field ((ht.vector g.host).field hx hk)
      (h.toSound.index (member D hk))
    have hu := ((lit (B := B) (I := I) 2).mul (register (ht.reg a.param))).mul (register (ht.reg a.maximum))
    exact .no hy (lit 1) (by omega) (.yes hy (lit 2) hj' (.val (hu.mul ((hr.mul hv).add hn))))
  simp only [show i%3 = 2 by omega]
  exact .no hy (lit 1) (by omega) (.no hy (lit 2) (by omega)
    (.val ((register (ht.reg a.scale)).mul hv)))

end ExportRows

def exportCode := make 224 ExportRows.recipe

set_option maxRecDepth 8192 in
theorem export_spec : Export exportCode := by
  intro B W D P m hb a g h row hc r I
  have hs := ExportRows.describes hb a g h hc r I
  have ht := make_spec (d := 224) hs
  refine ht.weaken ?_ (fun _ hh => hh) (fun u _ hu =>
    ⟨_,_,_,_,List.Perm.refl _,hu,h.finish hc,fun _ hi => ExportRows.code h row hi⟩)
  rw [ExportRows.len,List.length_range]
  change tabCost (3*D.n) 3 ≤ D.fee / 2
  unfold tabCost Data.fee
  omega

end DSA.RAM.UnitHeap.Multi
