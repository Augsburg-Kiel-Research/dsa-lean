/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinReduction
public import DSA.BatchTape

@[expose] public section

/-!
# The upper value computed by the batch tape program

A nominal interval and its rounded interval occupy the same
integer slots whenever both bottoms and the capacity lie on
the g-grid. Thus the padded search computes U exactly.
-/
namespace DSA.Join.BatchPair
open Batch Machine

variable {ι : Type} {X : Instance ι} {g : ℚ}

theorem round_aligned (hg : 0 < g) {x : ι → ℕ} {C : ℕ}
    (hy : X.Fits (fun i => (Code.slot g (x i):ℝ)) (Code.slot g C)) :
    ((grid X g hg).scale g hg).Fits (fun i => (Code.slot g (x i):ℝ)) (Code.slot g C) := by
  have step (i : ι) (d : ℕ) (h : (Code.slot g (x i):ℝ) + X.height i ≤ Code.slot g d) :
      (Code.slot g (x i):ℝ) + ((grid X g hg).scale g hg).height i ≤ Code.slot g d := by
    have hu : g*x i + X.height i ≤ g*d := by exact_mod_cast h
    have hk : x i ≤ d := by
      exact_mod_cast (mul_le_mul_iff_right₀ hg).mp
        ((le_add_of_nonneg_right (X.pos i).le).trans hu)
    have ht : units X g i ≤ d - x i := by
      rw [units,Nat.ceil_le,Nat.cast_sub hk,div_le_iff₀ hg]
      linarith
    have hz : (x i:ℚ) + units X g i ≤ d := by exact_mod_cast (show x i + units X g i ≤ d by omega)
    rw [Instance.scale_height,integral X hg i]
    unfold Code.slot
    exact_mod_cast (show g*x i + g*(units X g i:ℚ) ≤ g*d from by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left hz hg.le)
  exact ⟨hy.nonneg,hy.bottom,fun i => step i _ (hy.top i),
    fun i j hn hm => (hy.sep i j hn hm).imp (step i _) (step j _)⟩

variable {n : ℕ} {p : Params} {Y : Instance (Fin n)} {r : Fin n → Fin p.Q}

theorem run_exact (V : Instance (Fin n)) (p : Params) (hm : ∀ i, p.u ≤ V.height i)
    (hp : V.peak ≤ 2) :
    let w := Code.sweep p.g (rows V) (budget p.D)
    V.Fits (fun i => (Code.read p.g w i.val : ℝ)) (Code.height p.g w) ∧
    (Code.height p.g w:ℝ) = opt ((grid V p.g p.gp).scale p.g p.gp) := by
  let Z := grid V p.g p.gp
  have hi := integral V p.gp
  have hl := live_limit V p.u p.up hm hp p.live
  have hu (i) := mul_le_mul_of_nonneg_left (hm i) p.pos.le
  have hk := grid_limit V p.gp p.a p.pos hu hp p.height
  obtain ⟨C,x,_,hx,ho⟩ := hi.search (List.nodup_finRange n) (fun _ => List.mem_finRange _)
  have hc : C ≤ ⌈Z.peak⌉₊ ^ 2 := by
    exact_mod_cast ho _ (Z.feasible_square hi.unit (Nat.le_ceil _))
  obtain ⟨ht,hc'⟩ := Code.credit p.dp hk hc
  have hf : V.Fits (fun i => (Code.slot p.g (x i) : ℝ)) (Code.slot p.g C) := by
    have hh := (back V p.gp).restore (H := C) (y := fun i => x i) (by simpa using hx)
    simpa [Sweep.expand,Code.slot] using hh
  obtain ⟨hs,he⟩ := Code.sweep_le V p.gp hl ht hc' hf
  let w := Code.sweep p.g (rows V) (budget p.D)
  refine ⟨hs,le_antisymm ((Rat.cast_le.mpr he).trans ?_)
    (opt_le ⟨_,round_aligned (X := V) p.gp (x := fun i : Fin n => (w.2.lookup i.val).getD 0) (C := w.1) hs⟩)⟩
  rw [Code.slot,Rat.cast_mul,Rat.cast_natCast,scaled_opt]
  exact mul_le_mul_of_nonneg_left (ho _ (opt_feasible Z)) (Rat.cast_nonneg.mpr p.gp.le)

theorem upper_program (hr : Compatible Y p r) (hx : Y.peak = 1) :
    let w := Code.program (Code.source Y p r) (budget p.D)
    ∃ y : Fin n → ℚ, w.2 = List.ofFn y ∧
      Y.Fits (fun i => (y i:ℝ)) w.1 ∧ (w.1:ℝ) = opt (upper (Code.queues hr)) := by
  rw [Code.program_eq hr]
  let R := Code.queues hr
  have hh : (Code.instanceOf hr).peak ≤ 2 :=
    (Reduction.relabel_peak _ _).trans (R.peak hx.le)
  obtain ⟨hf,he⟩ := run_exact (Code.instanceOf hr) p (fun i => R.large (Code.perm hr i)) hh
  have hg : R.family.objects.Fits (fun i => (Code.vector hr i:ℝ))
      (Code.height p.g (Code.winner hr)) := Code.unlabel (e := Code.perm hr) hf
  refine ⟨Code.original hr,rfl,?_,he.trans ?_⟩
  · have hh' := R.expansion.restore (y := Code.vector hr) hg
    simpa [Sweep.expand,Code.original,R] using hh'
  · let U := upper R
    let V := (grid (Code.instanceOf hr) p.g p.gp).scale p.g p.gp
    obtain ⟨_,hu⟩ := opt_feasible U
    obtain ⟨_,hv⟩ := opt_feasible V
    exact le_antisymm
      (opt_le ⟨_,Reduction.relabel_fits (Code.perm hr) hu⟩)
      (opt_le ⟨_,Code.unlabel (e := Code.perm hr) (Y := U) hv⟩)

end DSA.Join.BatchPair
