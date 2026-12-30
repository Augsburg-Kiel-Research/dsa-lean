/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectExponent
public import DSA.ProjectCatalog
public import DSA.BatchTapeSearchTime

@[expose] public section

namespace DSA.Project.Code

/-! The projected search uses the bounded layout sweep with integer
bottom candidates. Its exact grid optimum is used as a comparison.
The winning addresses are expanded through the catalog. -/

open Machine Batch.Code

def solve (τ g : ℚ) (rs : List Row) (credit : ℕ) : ℚ × List ℚ :=
  let v := SweepTape.assemble Tiny.solve (τ,rs)
  let w := sweep g v.1 credit
  ((1+τ)*height g w,v.2.map fun b => (1+τ)*read g w b.1+b.2)

variable {n : ℕ} (X : Instance (Fin n)) (p : Params) {A : ℕ}
    (hA : needed p ≤ base p ^ (A*p.q))

include hA in
theorem scaled (hm : ∀ i, p.h ≤ X.height i) (h : X.peak ≤ 2) :
    let w := sweep p.g (rows X) (pad A p.q (d p))
    X.Fits (fun i => (read p.g w i.val : ℝ)) (height p.g w) ∧
      ∀ T, X.Feasible T → (height p.g w : ℝ) ≤ (1+p.b)*T := by
  let Z := Batch.grid X p.g p.gp
  have hi := Batch.integral X p.gp
  have ht : 2 ≤ (live p:ℚ)*p.h := (div_le_iff₀ p.hp).mp (Nat.le_ceil _)
  have hl := Batch.live_limit X p.h p.hp hm h ht
  have hu (i) : p.g ≤ p.b*X.height i := mul_le_mul_of_nonneg_left (hm i) p.bp.le
  have he : (1+p.b)/p.g * 2 ≤ grid p := by
    refine le_trans ?_ (Nat.le_ceil (4/p.g))
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith [p.b1]) p.gp.le
  have hk := Batch.grid_limit X p.gp p.b p.bp hu h he
  obtain ⟨C,x,_,hx,ho⟩ := hi.search (List.nodup_finRange n) (fun _ => List.mem_finRange _)
  have hc : C ≤ ⌈Z.peak⌉₊ ^ 2 := by
    exact_mod_cast ho _ (Z.feasible_square hi.unit (Nat.le_ceil _))
  obtain ⟨hp,hc'⟩ := authorization p hA (hc.trans (Nat.pow_le_pow_left hk _))
  have hf : X.Fits (fun i => (slot p.g (x i) : ℝ)) (slot p.g C) := by
    have hh := (Batch.back X p.gp).restore (H := C) (y := fun i => x i) (by simpa using hx)
    simpa [DSA.Sweep.expand,slot] using hh
  obtain ⟨hs,he'⟩ := sweep_le X p.gp hl hp hc' hf
  refine ⟨hs,?_⟩
  rintro T ⟨y,hy⟩
  apply (Rat.cast_le.mpr he').trans
  have hg : (0 : ℝ) < p.g := by exact_mod_cast p.gp
  have hb := ho _ ⟨_,hy.dilate (c := (1+(p.b:ℝ))/p.g) (Y := Z)
    (by exact_mod_cast (show 0 ≤ (1+p.b)/p.g from
      div_nonneg (add_nonneg zero_le_one p.bp.le) p.gp.le))
    (fun _ _ h => h) (fun i => by exact_mod_cast Batch.increase X p.gp p.b p.bp hu i)⟩
  rw [slot,Rat.cast_mul,Rat.cast_natCast]
  apply (mul_le_mul_of_nonneg_left hb hg.le).trans
  rw [← mul_assoc,mul_div_cancel₀ _ hg.ne']

include hA in
theorem solve_spec (hx : X.peak = 1) :
    let w := solve p.τ p.g (rows X) (pad A p.q (d p))
    ∃ z : Fin n → ℚ, w.2 = List.ofFn z ∧ X.Fits (fun i => (z i : ℝ)) w.1 ∧
      ∀ {y H}, X.Fits y H → Partition X p y → (w.1:ℝ) ≤ (1+p.ε)*H := by
  obtain ⟨P,hP,h⟩ := assemble_spec p hx
  let w := sweep p.g (rows P.Z) (pad A p.q (d p))
  let v (i : Fin P.m) := read p.g w i.val
  obtain ⟨hs,hb⟩ := scaled P.Z p hA h.minimum h.peak
  simp only [solve,hP,SweepTape.Projection.packet,List.map_ofFn]
  refine ⟨DSA.Sweep.expand (1+p.τ) P.owner P.offset v,rfl,
    h.expansion.restore (y := v) hs,?_⟩
  intro y H hy hp
  have he := hb _ (h.comparison hy hp)
  have ht : 0 ≤ (1+p.τ:ℚ) := (add_pos zero_lt_one p.τp).le
  have hf := mul_le_mul_of_nonneg_left he (by exact_mod_cast ht : (0:ℝ) ≤ ((1+p.τ:ℚ):ℝ))
  have hh := mul_le_mul_of_nonneg_right (Rat.cast_le (K := ℝ) |>.mpr p.ratio) hy.nonneg
  push_cast at hh hf ⊢
  change (1+(p.τ:ℝ)) * (height p.g w:ℝ) ≤ _
  apply hf.trans
  simpa only [mul_assoc] using hh

end DSA.Project.Code
