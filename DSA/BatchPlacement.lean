/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchRows

@[expose] public section

/-!
# Feasibility of the unrounded batch instance
-/
namespace DSA.Batch
open Finset
open scoped Classical

variable {ι κ ρ : Type} [Fintype κ] [Fintype ρ]
variable {X : Instance ι} {S : Finset ι} {W H Z a V : ℝ}

namespace Comparison
variable (C : Comparison X S W H Z ρ)

theorem higher (ha : 0 ≤ a) (i : ι) (hi : i ∉ S) :
    (1+2*a)*C.address i + X.height i ≤ (1+2*a)*H := by
  apply (add_le_add_right (le_mul_of_one_le_left (X.height_pos i).le
    (by linarith : 1 ≤ 1+2*a)) _).trans
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (C.bounds i hi).2 (by positivity)

theorem avoid (ha : 0 ≤ a) (i : ι) (hi : i ∉ S) (r : Option ρ)
    (t : ℚ) (ht : X.Active i t) (hr : ∀ s, r = some s → (C.windows s).live t) :
    Separate ((1+2*a)*C.address i) (X.height i) (C.base a r) (C.cap a r) := by
  cases r with
  | none => exact Or.inl (C.higher ha i hi)
  | some r =>
    exact (C.free i hi r t ht (hr r rfl)).enlarge (by positivity : 0 ≤ 1+2*a)
      (le_mul_of_one_le_left (X.height_pos i).le (by linarith)) le_rfl

end Comparison

namespace Family
variable (F : Family X S a V κ)

def individuals (X : Instance ι) (S : Finset ι) : Instance {i // i ∉ S} where
  start i := X.start i
  stop i := X.stop i
  height i := X.height i
  valid i := X.valid i
  pos i := X.pos i

abbrev Object := {i // i ∉ S} ⊕ F.Label
def objects : Instance F.Object := Box.combine (individuals X S) F.boxes

theorem feasible (C : Comparison X S W H Z ρ)
    (ha : 0 ≤ a) (ha' : a ≤ 1/100) (hw : 0 < W) (hw' : W ≤ 1) (hv : 0 < V)
    (hV : Fintype.card κ * V ≤ a*W/32) :
    F.objects.Feasible ((1+3*a)*(H+Z)) := by
  obtain ⟨f,hf,hr⟩ := F.route ha C.portions
  choose z hz hs using fun r => pack_rows F.boxes f r hv
    (fun t => (hr r t).trans (C.enough ha ha' hw hw' hV r t))
  let y (b : F.Label) := C.base a (f b) + z (f b) b
  let u (i : ι) := (1+2*a)*C.address i
  have hh (b : F.Label) : 0 ≤ z (f b) b ∧ z (f b) b + F.boxes.height b ≤ C.cap a (f b) := by
    rw [F.uniform]
    exact hz _ b rfl
  have hl (b : F.Label) (t : ℚ) (ht : F.boxes.Active b t) :
      ∀ r, f b = some r → (C.windows r).live t :=
    fun r he => (hf _ _ he).live ht
  have hx (i : ι) (hi : i ∉ S) (b : F.Label) (t : ℚ) (ht : X.Active i t)
      (hb : F.boxes.Active b t) : Separate (u i) (X.height i) (y b) (F.boxes.height b) := by
    have e := (C.avoid ha i hi (f b) t ht (hl _ _ hb)).inside
      (p := 0) (u := (X.height i:ℝ)) ⟨le_rfl,by simp⟩ (hh b)
    simpa only [add_zero] using e
  have hh' := zero_le_one.trans C.height
  have hz' := C.cost
  have hscale : 1 ≤ 1+2*a := by linarith
  refine ⟨Sum.elim (fun i => u i.val) y,by positivity,?_,?_,?_⟩
  · rintro (i|b)
    · exact mul_nonneg (by positivity : 0 ≤ 1+2*a) (C.bounds _ i.property).1
    · exact add_nonneg (C.within ha _).1 (hh b).1
  · rintro (i|b)
    · exact (C.higher ha _ i.property).trans (mul_le_mul (by linarith) (by linarith) hh'
        (by positivity))
    · change y b + F.boxes.height b ≤ _
      unfold y
      rw [add_assoc]
      exact (add_le_add_right (hh b).2 _).trans (C.within ha _).2
  · rintro (i|b) (j|c) hn hm
    · exact (C.big _ i.property _ j.property (fun e => hn (congrArg Sum.inl (Subtype.ext e))) hm).enlarge
        (by positivity : 0 ≤ 1+2*a) (le_mul_of_one_le_left (X.height_pos _).le hscale)
        (le_mul_of_one_le_left (X.height_pos _).le hscale)
    · obtain ⟨t,hi,hc⟩ := F.objects.meet_iff.mp hm
      exact hx _ i.property _ t hi hc
    · obtain ⟨t,hb,hj⟩ := F.objects.meet_iff.mp hm
      exact (hx _ j.property _ t hj hb).swap
    · change Separate (y b) (F.boxes.height b) (y c) (F.boxes.height c)
      by_cases he : f b = f c
      · have ht := hs _ b c rfl he.symm (fun e => hn (congrArg Sum.inr e)) hm
        unfold y
        rw [← he,F.uniform,F.uniform]
        exact ht.imp (fun h => by rw [add_assoc]; exact add_le_add_right h _)
          (fun h => by rw [add_assoc]; exact add_le_add_right h _)
      · obtain ⟨t,hb,hc⟩ := F.objects.meet_iff.mp hm
        exact (C.distinct ha _ _ he t (hl _ _ hb) (hl _ _ hc)).inside (hh _) (hh _)

end Family
end DSA.Batch
