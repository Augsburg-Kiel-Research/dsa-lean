/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueCount
public import DSA.NearBudget
public import DSA.IntegerReduction

@[expose] public section

namespace DSA.Queue.Global
open Machine Layer Finset
open Machine.Boxing (Item item)

/-! Theorem 4, semantic statement on the row encodings. The original
integer reduction is called at accuracy 1/(4d), at most ε/4. Both
machines reconstruct the same task from their common input. -/

open Reduction

def prepare (s : Source) : Source := (4*s.1,Near.quarter s.1,s.2.2)
def run (s : Source) : Task := (s.1,reduceToIntegers (prepare s))
def construct := outputRows ∘ run
def identify := labels ∘ run
def restore (v : Source × List ℚ) :=
  recoverFromIntegers (prepare v.1,recover (run v.1) v.2)

def Limits (d : ℕ) {m : ℕ} (Z : Instance (Fin m)) (id : Fin m → Label) : Prop :=
  (∃ h : Fin m → ℕ, Z.Integral h ∧ ∀ i, 0 < h i) ∧
  Z.peak = ↑⌈Z.peak⌉₊ ∧
  (2*⌈Z.peak⌉₊).log2 ≤ 18350088194 * (4*d) * ((4*d).log2+1) ∧
  (univ.image Z.height).card ≤ 150323855360001 * (4*d)^2 * ((4*d).log2+1) ∧
  Compatible Z id ∧ (univ.image id).card ≤ queueBound d

def Spec (f : Construction) (g : Source → List Label) (r : Recovery) : Prop :=
  ∀ {n : ℕ} [Nonempty (Fin n)] (X : Instance (Fin n)) {ε : ℚ}, 0 < ε → ε ≤ 1 →
    ∃ (m : ℕ) (Z : Instance (Fin m)) (id : Fin m → Label), 0 < m ∧ m ≤ n^2 ∧
      f (request X ε) = Machine.rows Z ∧ g (request X ε) = List.ofFn id ∧
      Limits (Rounding.accuracy ε) Z id ∧
      ∀ (α : ℝ), 1 ≤ α → ∀ (y : Fin m → ℚ) (C : ℝ),
        Z.Approx α (fun i => (y i : ℝ)) C →
        ∃ (z : Fin n → ℚ) (B : ℝ), r (request X ε,List.ofFn y) = List.ofFn z ∧
          X.Approx (α * (1+ε)) (fun i => (z i : ℝ)) B

variable {n d : ℕ} {X : Instance (Fin n)} {w : Fin n → ℕ} {ε : ℚ}

theorem Ready.limits (h : Ready (task X d)) (hw : X.Integral w) (hp : ∀ i, 0 < w i)
    (hl : (2*⌈X.peak⌉₊).log2 ≤ 18350088194 * (4*d) * ((4*d).log2+1))
    (hk : (univ.image X.height).card ≤ 150323855360001 * (4*d)^2 * ((4*d).log2+1)) :
    Limits d h.output (label (task X d)) := by
  refine ⟨⟨_,h.integral hw,fun _ => hp _⟩,integer_peak (h.integral hw),?_,?_,
    h.compatible,h.count_poly hw hk hl⟩
  · exact (log_mono (Nat.mul_le_mul_left _ (Nat.ceil_mono h.peak_le))).trans hl
  have hh := h.height_subset
  rw [classes_eq] at hh
  exact (card_le_card hh).trans hk

theorem error_bound (hd : 0 < d) (hq : 0 < Near.quarter d)
    (hq' : Near.quarter d ≤ ε/4) (h1 : ε ≤ 1) :
    (1+1/(16*(d:ℝ))) * (1+(Near.quarter d : ℝ)) ≤ 1 + (ε : ℝ) := by
  have he : 1/(16*(d:ℝ)) = (Near.quarter d : ℝ)/4 := by
    unfold Near.quarter
    push_cast
    field_simp
    ring
  rw [he]
  have ha : (0:ℝ) < Near.quarter d := by exact_mod_cast hq
  have hb : (Near.quarter d : ℝ) ≤ ε/4 := by exact_mod_cast hq'
  have hc : (ε : ℝ) ≤ 1 := by exact_mod_cast h1
  nlinarith [mul_nonneg ha.le (show 0 ≤ 1 - (Near.quarter d : ℝ) by linarith)]

theorem prepare_eq (X : Instance (Fin n)) (ε : ℚ) :
    prepare (request X ε) = request X (Near.quarter (Rounding.accuracy ε)) := by
  simp [prepare,request,Near.accuracy_quarter]

theorem spec : Spec construct identify restore := by
  intro n hn X ε hε h1
  let d := Rounding.accuracy ε
  have hd : 0 < d := Rounding.accuracy_pos hε
  obtain ⟨hq,hq'⟩ := Near.quarter_le hε (show 1/ε ≤ d from Nat.le_ceil _)
  obtain ⟨m,Y,hm,hmn,he,⟨w,hw,hp⟩,_,hl,hk,ht⟩ := integer_spec X hq (by linarith)
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  rw [Near.accuracy_quarter] at hl hk
  have h := ready Y hd
  have ha : run (request X ε) = task Y d := by
    rw [run,prepare_eq,he]
    rfl
  refine ⟨_,h.output,label _,h.positive,?_,?_,?_,h.limits hw hp hl hk,?_⟩
  · apply h.output_length.trans
    have hu : (data (task Y d)).length = m := by simp [data_eq]
    rw [hu]
    exact Nat.pow_le_pow_left hmn _
  · rw [construct,Function.comp_apply,ha,h.rows]
  · rw [identify,Function.comp_apply,ha,labels_eq]
  intro α hα y C hy
  have hp' : 0 ≤ α * (1+1/(16*(d:ℝ))) :=
    mul_nonneg (by linarith) (by positivity)
  obtain ⟨z,B,hz,hb⟩ := ht _ hp' _ _ (h.transfer hα hy)
  refine ⟨z,B,?_,hb.1,?_⟩
  · simp only [restore,prepare_eq,ha,recover_eq]
    exact hz
  intro H hf
  apply (hb.2 H hf).trans
  apply mul_le_mul_of_nonneg_right _ hf.choose_spec.nonneg
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (error_bound hd hq hq' h1) (by linarith)

end DSA.Queue.Global
