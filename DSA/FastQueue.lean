/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.FastNormalization

@[expose] public section

/-!
# Consequence for unrestricted instances

For each positive M the reduction constructs the same queue instance.
The parameter Q is the number of labels that actually occur. The
guarantee is conditional on the comparison benchmark at this M.
-/
namespace DSA.Batch
open Finset
open Queue.Global
open Reduction

variable {n m : ℕ} {ε : ℚ} {M : ℕ} [Nonempty (Fin n)]

def parameters (he : 0 < ε) (h1 : ε ≤ 1) (hm : 0 < M) [Nonempty (Fin m)]
    (tag : Fin m → Label) : Params where
  a := ε/128
  Q := (univ.image tag).card
  M := M
  pos := by positivity
  lim := by linarith
  queues := card_pos.mpr (univ_nonempty.image tag)
  count := hm

theorem fastqueue (X : Instance (Fin n)) (he : 0 < ε) (h1 : ε ≤ 1) :
    ∃ (m : ℕ) (Z : Instance (Fin m)) (tag : Fin m → Label) (_ : Nonempty (Fin m)),
      m ≤ n^2 ∧ construct (request X (ε/4)) = Machine.rows Z ∧
      identify (request X (ε/4)) = List.ofFn tag ∧
      (univ.image tag).card ≤ queueBound (Rounding.accuracy (ε/4)) ∧
      ∀ {M : ℕ} (hm : 0 < M),
        let p := parameters he h1 hm tag
        ∃ (R : Queues (normalize Z) p (Keys tag)) (A : ℚ) (y : Fin m → ℚ),
          R.tag = key tag ∧ R.search (List.finRange m) = some (A,y) ∧
          (A:ℝ) ≤ (1+5*(p.a:ℝ))*benchmark p (normalize Z) ∧
          (Good p (normalize Z) → ∃ (z : Fin n → ℚ) (B : ℝ),
            restore (request X (ε/4),List.ofFn fun i => Z.peak*y i) = List.ofFn z ∧
            X.Approx (1+ε) (fun i => (z i : ℝ)) B) := by
  obtain ⟨m,Z,tag,hmn,hn,hc,hi,hl,hrec⟩ :=
    Queue.Global.spec X (show 0 < ε/4 by positivity) (by linarith)
  let : Nonempty (Fin m) := ⟨⟨0,hmn⟩⟩
  obtain ⟨_,_,_,_,ht,hq⟩ := hl
  refine ⟨m,Z,tag,inferInstance,hn,hc,hi,hq,?_⟩
  intro M hm
  let p := parameters he h1 hm tag
  let R := grouped (p := p) Z tag ht le_rfl (List.finRange m) (List.nodup_finRange _) (by simp)
  obtain ⟨A,y,hs,hy,ha⟩ := (R.search_spec (xs := List.finRange m) (by simp) (normalized Z).le).1
  refine ⟨R,A,y,rfl,hs,ha,?_⟩
  intro hg
  have hh := recover_normalized Z (of_good hg hy ha)
  have he' : (p.a:ℝ) = ε/128 := by simp [p,parameters]
  have hr : 1 ≤ (1+5*(p.a:ℝ))^2 := one_le_pow₀ (by linarith [Contact.error p])
  obtain ⟨z,B,hz,hb⟩ := hrec _ hr _ _ hh
  refine ⟨z,B,hz,hb.1,fun T hT => (hb.2 T hT).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ hT.choose_spec.nonneg
  rw [mul_comm,he',Rat.cast_div,Rat.cast_ofNat]
  exact ratio (by exact_mod_cast he.le) (by exact_mod_cast h1)

end DSA.Batch
