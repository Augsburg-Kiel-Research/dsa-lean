/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinRequest

@[expose] public section

/-!
# Unrestricted approximation from a guarantee on the upper value

The interface is shared by the equal-pair and the one-unit
versions. It allows only the cell count to depend on the local
law. The queue construction and the search program are common.
-/
namespace DSA.Join.BatchPair.Tape
open Batch Machine

variable {M : ℕ → ℕ} {d n : ℕ} {ε : ℚ}

structure Sufficient (M : ℕ → ℕ) : Prop where
  positive : ∀ d, 0 < d → 0 < M d
  guarantee : ∀ {d : ℕ} (hd : 0 < d) {n : ℕ} {Y : Instance (Fin n)}
    (R : Queues Y (params M hd (positive d hd)) (Fin (count d))),
    Queue.Compatible Y R.tag → Y.peak = 1 →
    opt (upper R) ≤ (1+11*(↑(1/(accuracy d:ℚ):ℚ):ℝ))*opt Y

theorem sufficient {c m k : ℕ} (law : LocalLaw c m k) (hk : 0 < k) :
    Sufficient (choice c m k) := by
  have hp (d : ℕ) (hd : 0 < d) : 0 < choice c m k d := by
    unfold choice cells accuracy
    positivity
  refine ⟨hp,?_⟩
  intro d hd n Y R hc hx
  exact reduction R law hk (A := accuracy d) (by simp [params,one_div]) le_rfl hc hx

theorem error (he : 0 < ε) (h1 : ε ≤ 1) (hd : 1/ε ≤ (d:ℚ)) :
    (1+11*(↑(1/(accuracy d:ℚ):ℚ):ℝ))*(1+(Near.quarter d:ℝ)) ≤ 1+(ε:ℝ) := by
  have hu := Near.quarter_le he hd
  have hx : (Near.quarter d:ℝ) ≤ (ε:ℝ)/4 := by exact_mod_cast hu.2
  have hp := Rat.cast_pos (K := ℝ) |>.mpr hu.1
  have hh : (ε:ℝ) ≤ 1 := by exact_mod_cast h1
  have heq : (↑(1/(accuracy d:ℚ):ℚ):ℝ) = (Near.quarter d:ℝ)/32 := by
    simp [accuracy,Near.quarter,div_eq_mul_inv]
    ring
  rw [heq]
  nlinarith

theorem recovered (h : Sufficient M) (X : Instance (Fin n)) [Nonempty (Fin n)]
    (he : 0 < ε) (h1 : ε ≤ 1) (hd : 1/ε ≤ (d:ℚ)) :
    ∃ (y : Fin n → ℚ) (H : ℝ),
      recover M d (budget (degree M d)) (Reduction.request X (Near.quarter d)) = List.ofFn y ∧
      X.Approx (1+(ε:ℝ)) (fun i => (y i:ℝ)) H := by
  have hp : 0 < d := Nat.cast_pos.mp ((one_div_pos.mpr he).trans_le hd)
  have hm := h.positive d hp
  have hu := Near.quarter_le he hd
  let s := Reduction.request X (Near.quarter d)
  let p := params M hp hm
  obtain ⟨m,Z,r,hmn,_,hc,hi,hl,hrec⟩ := Queue.Global.spec X hu.1 (by linarith)
  let : Nonempty (Fin m) := ⟨⟨0,hmn⟩⟩
  rw [Near.accuracy_quarter] at hl
  obtain ⟨t,ht,ht'⟩ := batch_eq hp hm s hc hi hl
  have hg := compatible_of_all (p := p) ht
  obtain ⟨x,hx,hf,ho⟩ := upper_program hg (normalized Z)
  have hq := h.guarantee hp (Code.queues hg) ht (normalized Z)
  let α : ℝ := 1+11*(p.a:ℝ)
  have hα : 1 ≤ α := le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (Rat.cast_nonneg.mpr p.pos.le))
  have hs : (normalize Z).Approx α (fun i => (x i:ℝ))
      (Code.program (Code.source (normalize Z) p t) (budget p.D)).1 :=
    ⟨hf,fun _ hT => ho.le.trans (hq.trans
      (mul_le_mul_of_nonneg_left (opt_le hT) (zero_le_one.trans hα)))⟩
  obtain ⟨z,H,hz,hb⟩ := hrec α hα _ _ (recover_normalized Z hs)
  refine ⟨z,H,?_,hb.1,fun T hT => (hb.2 T hT).trans
    (mul_le_mul_of_nonneg_right (error he h1 hd) hT.choose_spec.nonneg)⟩
  rw [recover,← degree_eq hp hm,ht',hc,Machine.peak_eq,hx,Reduction.scaleAddresses,List.map_ofFn]
  exact hz

theorem tighten (X : Instance (Fin n)) [Nonempty (Fin n)]
    {y : Fin n → ℚ} {r H : ℝ} (h : X.Approx r (fun i => (y i:ℝ)) H) :
    ∃ U : ℚ, X.Approx r (fun i => (y i:ℝ)) U := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => (y j:ℝ) + X.height j) Finset.univ_nonempty
  refine ⟨y i + X.height i,?_⟩
  rw [Rat.cast_add]
  exact ⟨⟨add_nonneg (h.1.bottom i) (X.height_pos i).le,h.1.bottom,
    fun j => hi j (Finset.mem_univ _),h.1.sep⟩,fun T hT => (h.1.top i).trans (h.2 T hT)⟩

theorem run_correct (h : Sufficient M) (X : Instance (Fin n)) (he : 0 < ε) (h1 : ε ≤ 1)
    (hd : 1/ε ≤ (d:ℚ)) :
    ∃ (y : Fin n → ℚ) (H : ℚ), run M d (budget (degree M d)) (ε,Machine.rows X) = List.ofFn y ∧
      X.Approx (1+(ε:ℝ)) (fun i => (y i:ℝ)) H ∧
      ((∃ t, X.Integral t) → ∀ i, ∃ b : ℕ, y i = b) := by
  cases n with
  | zero =>
    refine ⟨Fin.elim0,0,by simp [run,rows],⟨?_,?_⟩,fun _ i => Fin.elim0 i⟩
    · exact ⟨by simp,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    · intro T hT
      have hh := hT.choose_spec.nonneg
      have hp := Rat.cast_pos (K := ℝ) |>.mpr he
      simp only [Rat.cast_zero]
      positivity
  | succ n =>
    obtain ⟨y,H,hy,hb⟩ := recovered h X he h1 hd
    obtain ⟨z,hz,hg,hi⟩ := finish_correct X hb
    obtain ⟨U,hu⟩ := tighten X hg
    refine ⟨z,U,?_,hu,hi⟩
    have hh : (Machine.rows X).isEmpty = false := by simp [Machine.rows]
    rw [Reduction.request,Near.accuracy_quarter] at hy
    simp only [run,hh,Bool.false_eq_true,ite_false,hy,hz]

end DSA.Join.BatchPair.Tape
