/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinParityOrder

@[expose] public section

/-!
# The shifted odd stack

The right grid begins at zero and sees a blank position before
and after the odd blocks. The left grid skips those two positions.
Both grids use the very same central addresses.
-/

namespace DSA.Join.Matchings.Order
open Finset Pivot
open scoped Classical

variable {ι : Type} [Fintype ι] {X : Instance ι} {t : ℚ} {d : ι → ℕ} (A : Order X t d)

def seq : Bool → List (Option ι)
  | false => A.evens ++ vertices A.odds
  | true => A.evens ++ none :: (vertices A.odds ++ [none])

def bonus (r : Bool) : ℕ := if r then 3 else 1

def mask (x : ℚ) (r : Bool) := stream (dim d) (testAt X x) (A.seq r)

noncomputable def index (r : Bool) (i : ι) := pos (dim d) (some i) (A.seq r)

noncomputable def bottom (i : ι) : ℚ := A.index true i

def translate (r : Bool) (n : ℕ) :=
  n + if r = false ∧ size (dim d) A.evens ≤ n then 1 else 0

theorem translate_lower (r : Bool) (n : ℕ) : n ≤ A.translate r n := Nat.le_add_right _ _

theorem translate_upper (r : Bool) (n : ℕ) : A.translate r n + bonus r ≤ n+3 := by
  cases r <;> simp [translate,bonus]
  split <;> omega

theorem translate_step {n k : ℕ} (r : Bool) (h : n ≤ k) :
    A.translate r n + (k-n) ≤ A.translate r k := by
  unfold translate
  by_cases hn : r = false ∧ size (dim d) A.evens ≤ n
  · rw [ite_eq_left hn,ite_eq_left (And.intro hn.1 (hn.2.trans h))]
    omega
  · rw [ite_eq_right hn]
    split <;> omega

theorem member (r : Bool) (i : ι) (hi : i ∈ X.live t) : some i ∈ A.seq r := by
  have hh : some i ∈ A.evens ++ vertices A.odds := A.perm.mem_iff.mpr
    (List.mem_append_left _ (List.mem_map.mpr ⟨i,mem_toList.mpr hi,rfl⟩))
  cases r
  · exact hh
  · simp [seq] at hh ⊢
    exact hh

theorem same_position (hd : X.Integral d) (r : Bool) (i) (hi : i ∈ X.live t) :
    A.translate r (A.index r i) = A.index true i := by
  cases r
  · have hp : 0 < d i := by
      have hh := X.pos i
      rw [hd i] at hh
      exact_mod_cast hh
    by_cases he : some i ∈ A.evens
    · have ht := top (dim d) he
      simp only [dim] at ht
      simp only [translate,index,seq,pos_left _ he]
      rw [ite_eq_right (by omega),add_zero]
    · have ho : some i ∈ vertices A.odds := (List.mem_append.mp (A.member false i hi)).resolve_left he
      simp only [translate,index,seq,pos_right _ he,pos,Option.some_ne_none,↓reduceIte,
        pos_left _ ho,dim]
      rw [ite_eq_left (And.intro True.intro (Nat.le_add_right _ _))]
      omega
  · simp [translate]

theorem seq_weight (f : Option ι → ℕ) (r : Bool) :
    ((A.seq r).map f).sum = ((X.live t).toList.map (f ∘ some)).sum +
      (A.dummy + if r then 2 else 0)*f none := by
  have he := (A.perm.map f).sum_eq
  simp only [List.map_append,List.sum_append,List.map_map,List.map_replicate,
    List.sum_replicate,smul_eq_mul] at he
  simp at he
  cases r <;> simp [seq,add_mul] <;> omega

theorem mask_count (hd : X.Integral d) (r : Bool) (x : ℚ) :
    ((A.mask x r).count true : ℚ) = mass X (present X (X.live t) x) := by
  unfold mask
  rw [stream_count,A.seq_weight]
  simp only [testAt,dim,Bool.false_eq_true,↓reduceIte,mul_zero,add_zero,Function.comp_def,
    decide_eq_true_eq]
  rw [mass,present,sum_filter]
  simp [show ∀ i, X.height i = d i from hd]

theorem stack_size (hd : X.Integral d) :
    (size (dim d) (A.seq true) : ℚ) ≤ X.peak+3 := by
  rw [size,A.seq_weight]
  have he : (((X.live t).toList.map (dim d ∘ some)).sum : ℚ) = X.load t := by
    rw [Instance.load]
    simp [show ∀ i, X.height i = d i from hd,dim,Function.comp_def]
  push_cast
  norm_num [dim,Function.comp_def] at *
  have hh : (A.dummy:ℚ) ≤ 1 := by exact_mod_cast A.small
  linarith [X.load_le_peak t]

theorem stack (hd : X.Integral d) : Stack X t (X.peak+3) A.bottom := by
  refine ⟨by linarith [X.peak_nonneg],fun i hi => Nat.cast_nonneg _,fun i hi => ?_,
    fun i hi j hj hn => ?_⟩
  · apply le_trans _ (A.stack_size hd)
    rw [bottom,hd]
    exact_mod_cast top (dim d) (A.member true i hi)
  · have hh := separate (dim d) (A.member true i hi) (A.member true j hj)
      (show some i ≠ some j by simpa)
    rw [Clear,bottom,bottom,hd,hd]
    exact_mod_cast hh

end DSA.Join.Matchings.Order
