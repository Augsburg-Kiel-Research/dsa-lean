/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchSearch

@[expose] public section

/-!
# Routing only the smallest queues

Use one common comparison for all marked requests. The routing
lemma acts on the subset that requires batching. Individual
marked requests retain their portions. Their contribution is
added back before applying the rectangle and overflow bounds.
-/

namespace DSA.Join.Transport
open Finset Batch
open scoped Classical
noncomputable section

variable {ι κ ρ : Type} [Fintype κ] [Fintype ι] [Fintype ρ] [DecidableEq ι]
    {X : Instance ι} {S T : Finset ι} {W H Z a V : ℝ} (F : Family X S a V κ)

def marked (T : Finset ι) :=
  univ.filter (Sum.elim (fun i : {i // i ∉ S} => i.val ∈ T) (fun _ : F.Label => True))

@[simp] theorem individual (i : {i // i ∉ S}) :
    Sum.inl i ∈ marked F T ↔ i.val ∈ T := by simp [marked]

@[simp] theorem all_boxes (i : F.Label) : Sum.inr i ∈ marked F T := by simp [marked]

def sendTo (w : ι → Option ρ → ℝ) (f : F.Label → Option ρ) : F.Object → Option ρ → ℝ :=
  Sum.elim (fun i => w i.val) (fun b r => if f b = r then V else 0)

variable (C : Comparison X T W H Z ρ)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem restricted (hs : S ⊆ T) : Portions X S C.windows C.share :=
  ⟨fun _ hi => C.portions.nonneg _ (hs hi), fun _ hi => C.portions.sum _ (hs hi),
   fun _ hi => C.portions.allowed _ (hs hi)⟩

theorem portions {f : F.Label → Option ρ}
    (hf : ∀ b r, f b = some r → Contains (C.windows r) F.boxes b) :
    Portions F.objects (marked F T) C.windows (sendTo F C.share f) := by
  refine ⟨?_,?_,?_⟩
  · rintro (i|b) hi r
    · exact C.portions.nonneg _ ((individual F i).mp hi) r
    · change 0 ≤ if f b = r then V else 0
      split
      · exact (F.uniform b) ▸ (F.boxes.height_pos b).le
      · exact le_rfl
  · rintro (i|b) hi
    · exact C.portions.sum _ ((individual F i).mp hi)
    · change (∑ r, if f b = r then V else 0) = (F.boxes.height b:ℝ)
      simp [F.uniform]
  · rintro (i|b) hi r hr
    · exact C.portions.allowed _ ((individual F i).mp hi) _ hr
    · apply hf
      by_contra hn
      simp [sendTo,hn] at hr

theorem time (_hs : S ⊆ T) (f : F.Label → Option ρ) (r : Option ρ) (t : ℚ) :
    atTime F.objects (marked F T) (sendTo F C.share f) r t =
      atTime X (T \ S) C.share r t + ((assigned F.boxes f r t).card:ℝ)*V := by
  let g (i : ι) := if i ∈ T ∧ X.Active i t then C.share i r else 0
  have he : ∑ i : {i // i ∉ S}, g i = ∑ i ∈ univ \ S, g i :=
    (sum_subtype (univ \ S) (p := fun i => i ∉ S) (fun i => by simp) g).symm
  have had : active X (T \ S) t = (univ \ S).filter fun i => i ∈ T ∧ X.Active i t := by
    ext i; simp [active,and_assoc,and_comm]
  have hb : ((assigned F.boxes f r t).card:ℝ)*V = ∑ b ∈ assigned F.boxes f r t, V := by
    simp
  unfold atTime
  rw [had,sum_filter,← he,hb,assigned,Instance.live,filter_filter,sum_filter]
  rw [active,marked,filter_filter,sum_filter,Fintype.sum_sum_type]
  congr 1
  · apply sum_congr rfl
    intro i _
    by_cases hi : i.val ∈ T <;> simp [g,hi,sendTo,Family.objects,Box.combine,Family.individuals,Instance.Active]
  apply sum_congr rfl
  intro b _
  by_cases hh : f b = r <;> simp [sendTo,Family.objects,Box.combine,Instance.Active,hh]

theorem cover (hs : S ⊆ T) (ha : 0 ≤ a) (ha' : a ≤ 1/100)
    (hw : 0 < W) (hw' : W ≤ 1) (hV : Fintype.card κ * V ≤ a*W/32) :
    ∃ w, Portions F.objects (marked F T) C.windows w ∧
      ∀ r t, atTime F.objects (marked F T) w r t ≤ C.cap a r := by
  obtain ⟨f,hf,hb⟩ := F.route ha (restricted C hs)
  refine ⟨_,portions F C hf,fun r t => ?_⟩
  rw [time F C hs]
  apply le_trans _ (C.enough ha ha' hw hw' hV r t)
  have he : atTime X (T \ S) C.share r t + atTime X S C.share r t =
      atTime X T C.share r t := by
    have hu : active X S t ⊆ active X T t :=
      fun i hi => mem_filter.mpr ⟨hs (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
    have hi : active X (T \ S) t = active X T t \ active X S t := by
      ext i
      by_cases hh : X.Active i t <;> simp [active,hh]
    unfold atTime
    rw [hi]
    exact sum_sdiff hu
  have hn : 0 ≤ atTime X (T \ S) C.share r t :=
    sum_nonneg fun i hi => C.portions.nonneg _ (mem_sdiff.mp (mem_filter.mp hi).1).1 _
  rw [← he]
  linarith [hb r t,mul_nonneg ha hn]

end
end DSA.Join.Transport
