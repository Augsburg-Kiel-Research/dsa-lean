/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMInitConfig
@[expose] public section

namespace DSA.RAM.Peak.Init
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

/-! The input is the compact word stream followed by the peak and one
screening result per job. All offsets are computed from the first word. -/

variable {n d B j : ℕ} [Nonempty (Fin n)] {X : Instance (Fin n)} {m : Mem}

def bound (n d : ℕ) := (budget n d)^10000

omit [Nonempty (Fin n)] in
set_option exponentiation.threshold 10000 in
theorem enough (n : ℕ) (hd : 0 < d) : Space n d (bound n d) :=
  space hd (Nat.le_self_pow (by decide : 10000 ≠ 0) _)

omit [Nonempty (Fin n)] in
theorem span_le (n d : ℕ) :
    Exact.span (bound n d) ≤ 240000*(n.size+(32768*d)^6+7)+3 := by
  unfold bound budget Restore.radius Exact.span Restore.degree
  rw [← pow_mul,← pow_mul,Nat.size_pow,precision_eq]
  unfold precision
  omega

def sheet (X : Instance (Fin n)) (d : ℕ) := Order.ranked X (Near.size X d) d

def data (X : Instance (Fin n)) (d : ℕ) : Words :=
  (sheet X d).data ++ (#[Restore.multiplier X d] ++ Array.ofFn (Nominal.observed X d))

theorem input_eq (X : Instance (Fin n)) (d : ℕ) :
    encodeInput (data X d) =
      ((sheet X d).input.toList ++ (↑(Restore.multiplier X d) :: output (Nominal.observed X d))).toArray := by
  apply Array.toList_inj.mp
  simp [encodeInput,data,Order.Sheet.input,output,Function.comp_def]

theorem length (X : Instance (Fin n)) (d : ℕ) : (data X d).size = 4*n+3 := by
  simp [data,Order.Sheet.length];omega

theorem front (hj : j < 3*n+2) :
    load (data X d) j = load (sheet X d).data j := by
  have hj' : j < (sheet X d).data.size := by rw [Order.Sheet.length];exact hj
  rw [load,data,Array.getElem?_append,ite_eq_left hj'];rfl

theorem peak_eq (X : Instance (Fin n)) (d : ℕ) :
    load (data X d) (3*n+2) = Restore.multiplier X d := by
  rw [load,data,Array.getElem?_append,Order.Sheet.length,ite_eq_right (by omega),Nat.sub_self];simp

theorem obs_eq (X : Instance (Fin n)) (d : ℕ) (i : Fin n) :
    load (data X d) (3*n+2+1+i.val) = Nominal.observed X d i := by
  simp [load,data,Order.Sheet.length]

theorem jobs : Term B (data X d) m Order.jobs n :=
  (lit 0).read (by rw [length];omega) ((front (by omega)).trans (Order.jobs_term
    (S := sheet X d) (B := B) (m := m)).2)

theorem param : Term B (data X d) m Order.param d :=
  (lit 1).read (by rw [length];omega) ((front (by omega)).trans (Order.param_term
    (S := sheet X d) (B := B) (m := m)).2)

def peakAddr := E.lit 3 * Order.jobs + E.lit 2
def peakWord := E.read peakAddr
def observedAt (i : E) := E.read (peakAddr + E.lit 1 + i)

theorem peakTerm : Term B (data X d) m peakWord (Restore.multiplier X d) :=
  (((lit 3).mul jobs).add (lit 2)).read (by rw [length];omega) (peak_eq X d)

theorem observedTerm {e : E} (u : Term B (data X d) m e j) (hj : j < n) :
    Term B (data X d) m (observedAt e) (Nominal.observed X d ⟨j,hj⟩) :=
  (((((lit 3).mul jobs).add (lit 2)).add (lit 1)).add u).read
    (by rw [length];omega) (obs_eq X d ⟨j,hj⟩)

omit [Nonempty (Fin n)] in
theorem Space.powers (h : Space n d B) (hd : 0 < d) :
    (Restore.degree d+1)^(Parameters.classes (Restore.degree d)+1) ≤ B := by
  have hc := Parameters.classes_le (Restore.large hd)
  apply le_trans _ h.power
  let D := Restore.degree d
  refine le_trans (Nat.pow_le_pow_left (show D+1 ≤ 2^D from Nat.lt_two_pow_self) _) ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.mul_le_mul_left D (by unfold D;omega : Parameters.classes D + 1 ≤ D^5)).trans_eq
    (pow_succ' D 5).symm

theorem Space.observed (h : Space n d B) (X : Instance (Fin n)) (hd : 0 < d)
    (i : Fin n) : Nominal.observed X d i ≤ B := by
  unfold Nominal.observed screened
  simp only [normalized (Near.compact_integral X d)]
  split
  · exact Nat.zero_le _
  rw [← proposal_eq (Restore.large hd)]
  exact (proposal_le (Restore.large hd) le_rfl).trans (h.powers hd)

omit [Nonempty (Fin n)] in
theorem size_le (X : Instance (Fin n)) (d : ℕ) (i : Fin n) :
    Near.size X d i ≤ Restore.multiplier X d := by
  have hi := ((Near.compact X d).height_le_peak i).trans (Nat.le_ceil _)
  rw [Near.compact_integral X d] at hi
  exact_mod_cast hi

omit [Nonempty (Fin n)] in
theorem Space.factor (h : Space n d B) (X : Instance (Fin n)) (hd : 0 < d) :
    Init.factor X d ≤ B := by
  have := (h.cells _ (factor_le X hd)).2.2
  omega

omit [Nonempty (Fin n)] in
theorem Space.peak (h : Space n d B) (X : Instance (Fin n)) (hd : 0 < d) :
    Restore.multiplier X d ≤ B := by
  have := h.factor X hd
  unfold Init.factor scale at this
  have := Nat.le_mul_of_pos_right (4*Restore.multiplier X d) (Nat.pow_pos (n := 18) (positive hd))
  omega

theorem Space.valid (h : Space n d B) (X : Instance (Fin n)) (hd : 0 < d) :
    Valid B (data X d) := by
  intro i
  have hn := h.jobs
  by_cases hi : i < 3*n+2
  · have hs : Order.Room (sheet X d) B := by
      refine ⟨?_,fun i => (size_le X d i).trans (h.peak X hd),?_,?_,Near.right_lt X⟩
      · have := h.stack
        unfold afterTmp basePtr loc slots at this
        omega
      · have hv := (Order.scale_bound (Restore.large hd) h.power).2.2.2.2.2.2.2.1
        rw [Restore.degree,precision_eq,precision] at hv
        change d ≤ B
        omega
      intro i
      exact ((Near.left_lt_right X i i).mpr (X.valid i)).trans (Near.right_lt X i)
    rw [front hi];exact hs.valid _
  by_cases he : i = 3*n+2
  · rw [he,peak_eq];exact h.peak X hd
  by_cases hj : i < 4*n+3
  · let k : Fin n := ⟨i-(3*n+2+1),by omega⟩
    rw [show i = 3*n+2+1+k.val by unfold k;simp;omega,obs_eq]
    exact h.observed X hd k
  have hh : (data X d).size ≤ i := by rw [length];omega
  simp [load,Array.getElem?_eq_none hh]

end DSA.RAM.Peak.Init
