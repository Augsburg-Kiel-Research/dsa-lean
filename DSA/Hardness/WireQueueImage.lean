/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireQueueBridge
public import DSA.Hardness.WireQueuePad

public import DSA.NearBudget
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace DSA.Hardness.Wire
namespace QueueSearch
open Turing.MultiTapeTM ComputableInPolyTime Machine Batch


open DSA.Queue.Global
open DSA.Reduction (request)
open Join.BatchPair.Tape (degree count accuracy)

variable {x : Query}

theorem inhabited (h : Valid x) : Nonempty (Fin x.2.2.length) := by
  by_contra neg
  have : IsEmpty (Fin x.2.2.length) := not_nonempty_iff.mp neg
  have small : (read _ h.proper).peak ≤ 0 := by
    apply Instance.peak_le
    intro t
    simp [Instance.load,Instance.live]
  rw [h.peak,Nat.cast_nonpos] at small
  exact (not_lt_of_ge small.le) ((by decide : 0 < 2).trans_le h.low)

def eps (d : ℕ) : ℚ := 1/d

theorem eps_pos (h : Valid x) : 0 < eps x.1 := one_div_pos.mpr (Nat.cast_pos.mpr h.positive)

theorem eps_le (h : Valid x) : eps x.1 ≤ 1 :=
  div_le_self (by decide : (0 : ℚ) ≤ 1) (by exact_mod_cast h.positive)

theorem quarter (d : ℕ) : Rounding.accuracy (eps d / 4) = 4*d := by
  have eq : eps d / 4 = DSA.Near.quarter d := by
    unfold eps DSA.Near.quarter
    rw [div_div, mul_comm]
  rw [eq,DSA.Near.accuracy_quarter]

theorem power_bound {m M : ℕ} [Nonempty (Fin m)] (N : ℕ → ℕ)
    (hx : Valid x) (tag : Fin m → Label) (hm : 0 < M) (hM : M ≤ N x.1)
    (bound : (Finset.univ.image tag).card ≤ queueBound (Rounding.accuracy (eps x.1/4))) :
    (parameters (eps_pos hx) (eps_le hx) hm tag).D ≤ degree N x.1 := by
  rw [quarter] at bound
  have eq : eps x.1/128 = 1/(accuracy x.1:ℚ) := by
    unfold eps accuracy
    push_cast
    rw [div_div, mul_comm]
  change ⌈((Finset.univ.image tag).card:ℚ)*M/(eps x.1/128)^2⌉₊ ≤ _
  rw [eq,one_div,inv_pow,div_inv_eq_mul,← Nat.cast_pow,← Nat.cast_mul,← Nat.cast_mul,
    Nat.ceil_natCast]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (bound.trans (Nat.le_succ _)) hM)

theorem bound (N : ℕ → ℕ) (x : Query) (hx : Valid x) (M : ℕ) (hm : 0 < M)
    (lim : M ≤ N x.1) : Fast.param (call x M) ≤ degree N x.1 := by
  have := inhabited hx
  obtain ⟨_,_,tag,_,_,_,_,limZ,run⟩ :=
    Fast.machine_correct (read _ hx.proper) (eps_pos hx) (eps_le hx)
  rw [call_eq hx.proper]
  exact (run hm).1.le.trans (power_bound N hx tag hm lim limZ.2.2.2.2.2)

/-- A single input fitting at its peak, together with the actual output
of the queue reduction. No width up to N suffices for this output. -/
def Obstruction (N : ℕ → ℕ) : Prop :=
  ∃ (x : Query) (hx : Valid x), (read x.2.2 hx.proper).Feasible x.2.1 ∧
    ∃ (m : ℕ) (Z : Instance (Fin m)) (tag : Fin m → Label) (_ : Nonempty (Fin m)),
      let s := request (read _ hx.proper) (eps x.1/4)
      construct s = Machine.rows Z ∧ identify s = List.ofFn tag ∧
      Limits (4*x.1) Z tag ∧ ∀ M : ℕ, ∀ h : 0 < M, M ≤ N x.1 →
        ¬ Good (parameters (eps_pos hx) (eps_le hx) h tag) (normalize Z)

theorem separates_of_no_obstruction {N : ℕ → ℕ} (h : ¬ Obstruction N) :
    Separates {x | sweep N call ok x = true} := by
  intro x hx
  have := inhabited hx
  obtain ⟨m,Z,tag,ne,_,hc,hi,lim,run⟩ :=
    Fast.machine_correct (read _ hx.proper) (eps_pos hx) (eps_le hx)
  rw [quarter] at lim
  constructor
  · intro fit
    apply (sweep_iff _ _ _ _).mpr
    by_contra neg
    apply h
    refine ⟨x,hx,fit,m,Z,tag,ne,hc,hi,lim,?_⟩
    intro M hm le good
    obtain ⟨A,z,B,eq,hf,_,yes⟩ := (run hm).2
    apply neg
    refine ⟨M,hm,le,?_⟩
    rw [call_eq hx.proper,show (1/(x.1:ℚ)) = eps x.1 from rfl,eq,(ok_iff hx A z)]
    intro i
    apply (hf.top i).trans
    simpa [eps] using (yes good).2 _ fit
  · intro test
    obtain ⟨M,hm,_,accept⟩ := (sweep_iff _ _ _ _).mp test
    obtain ⟨A,z,B,eq,hf,_,_⟩ := (run hm).2
    rw [call_eq hx.proper,show (1/(x.1:ℚ)) = eps x.1 from rfl,eq,(ok_iff hx A z)] at accept
    refine ⟨_,?_,hf.bottom,accept,hf.sep⟩
    positivity

def limit (c k d : ℕ) := c*(d+1)^k

theorem limit_time (c k : ℕ) : ComputableInPolyTime (limit c k) encUnary encUnary :=
  unary_mul' (const c) ((unary_pow k).comp unary_succ)

theorem majorant (c k : ℕ) :
    ∃ B j : ℕ, ∀ d, degree (limit c k) d ≤ limit B j d := by
  open Join.BatchPair.Tape in
    exact (degree_poly ((Polynomial.num c).mul
      ((Polynomial.var.add (Polynomial.num 1)).pow k))).bound.exists_le

end QueueSearch
end DSA.Hardness.Wire
