/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinRoute
public import DSA.JoinTransfer
public import DSA.JoinFrame

@[expose] public section

/-!
# A comparison after batching

The first routing pass dilates the windows and unmarked
addresses by 1+2a. A second comparison can now be used on
the split instance, including all new copies.
-/
namespace DSA.Join.Transport
open Finset Batch
open scoped Classical
noncomputable section

variable {ι κ ρ : Type} [Fintype κ] [Fintype ι] [Fintype ρ] [DecidableEq ι]
    {X : Instance ι} {S T : Finset ι} {W H a V : ℝ} (F : Family X S a V κ)

theorem promote (C : Comparison X T W H 0 ρ)
    (hs : S ⊆ T) (ha : 0 ≤ a) (ha' : a ≤ 1/100)
    (hw : 0 < W) (hw' : W ≤ 1) (hV : Fintype.card κ * V ≤ a*W/32) :
    Nonempty (Comparison F.objects (marked F T) W ((1+2*a)*H) (a*H) ρ) := by
  obtain ⟨w,hw₁,hw₂⟩ := cover F C hs ha ha' hw hw' hV
  have hh := zero_le_one.trans C.height
  have hd : 1 ≤ 1+2*a := by linarith
  have hp := zero_le_one.trans hd
  refine ⟨one_le_mul_of_one_le_of_one_le hd C.height,mul_nonneg ha hh,C.windows,
    fun r => (1+2*a)*C.width r,fun r => (1+2*a)*C.start r,?_,?_,?_,
    Sum.elim (fun i => (1+2*a)*C.address i.val) (fun _ => 0),?_,?_,?_,
    w,hw₁,fun r t => hw₂ (some r) t,fun t => ?_⟩
  · intro r
    exact (C.wide r).trans (le_mul_of_one_le_left (hw.le.trans (C.wide r)) hd)
  · intro r
    rw [← mul_add]
    exact ⟨mul_nonneg hp (C.valid r).1,mul_le_mul_of_nonneg_left (C.valid r).2 hp⟩
  · intro r s hn t hr hs'
    exact (C.apart r s hn t hr hs').enlarge hp le_rfl le_rfl
  · rintro (i|b) hi
    · have h := mt (individual F i).mpr hi
      exact ⟨mul_nonneg hp (C.bounds _ h).1,C.higher ha _ h⟩
    · exact (hi (all_boxes F b)).elim
  · rintro (i|b) hi (j|c) hj hn hm
    · exact (C.big i.val (mt (individual F i).mpr hi) j.val (mt (individual F j).mpr hj)
        (fun e => hn (congrArg Sum.inl (Subtype.ext e))) hm).enlarge hp
        (le_mul_of_one_le_left (X.height_pos _).le hd)
        (le_mul_of_one_le_left (X.height_pos _).le hd)
    · exact (hj (all_boxes F c)).elim
    · exact (hi (all_boxes F b)).elim
    · exact (hi (all_boxes F b)).elim
  · rintro (i|b) hi r t ht hr
    · exact (C.free _ (mt (individual F i).mpr hi) r t ht hr).enlarge hp
        (le_mul_of_one_le_left (X.height_pos _).le hd) le_rfl
    · exact (hi (all_boxes F b)).elim
  · simpa [Comparison.cap] using hw₂ none t

end
end DSA.Join.Transport
