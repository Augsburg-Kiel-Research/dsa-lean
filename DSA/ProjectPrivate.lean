/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectDemand

@[expose] public section

namespace DSA.Project
open Finset
open scoped Classical
noncomputable section

/-! Fixed requests, including all large ones, can be inserted as
private entries by any monotone coordinate change preserving the
required widths. -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι} {p : Params}
  {D : Layout X p} {z : ι → ℚ} {F A B T K : Finset Seg} {R I J : Seg}

def mapped (f : ℚ → ℚ) (I : Seg) : Seg := (f I.1,f I.2)

theorem Apart.mapped {f : ℚ → ℚ} (h : Apart I J) (hf : Monotone f) :
    Apart (mapped f I) (mapped f J) := h.imp (hf ·) (hf ·)

def solo (D : Layout X p) (f : ℚ → ℚ) (i : ι) : Entry ι :=
  ⟨mapped f (D.addr i),bill X {i},False⟩

def singles (D : Layout X p) (f : ℚ → ℚ) (M : Finset ι) :=
  M.biUnion (fun i => {solo D f i})

variable {M : Finset ι} {f : ℚ → ℚ}

omit [Fintype ι] in
theorem solo_busy {t : ℚ} {i : ι} (h : (solo D f i).Busy X t) : X.Active i t := by
  obtain ⟨j,hj,hg⟩ := h
  by_cases h : j = i
  · exact h ▸ hj
  simp [solo,bill,h] at hg

omit [Fintype ι] in
theorem mem_singles {e : Entry ι} (h : e ∈ singles D f M) :
    ∃ i ∈ M, e = solo D f i := by
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp h
  exact ⟨i,hi,mem_singleton.mp he⟩

theorem solo_good (D : Layout X p) {i : ι} (hi : p.h < X.height i)
    (hw : X.height i ≤ width (mapped f (D.addr i)))
    (ha : p.η < X.height i → f (D.addr i).1 = z i) : (solo D f i).Good X p z := by
  have hh (j : ι) (h : 0 < (solo D f i).gain j) : j = i := by
    by_contra hn
    simp [solo,bill,hn] at h
  refine ⟨sub_pos.mp ((X.pos _).trans_le hw),⟨i,by simp [solo,bill,X.pos i]⟩,?_,?_,?_,
    fun _ => ⟨i,hi,hw,hh⟩,fun h => False.elim h⟩
  · intro j
    simp only [solo,bill]
    split
    · exact (X.pos _).le
    exact le_rfl
  · intro j _ hj
    rw [hh j hj]
    simp [solo,bill]
  intro j hj hg
  obtain rfl := hh j hg
  exact ha hj

theorem singles_plan (D : Layout X p) (hf : Monotone f)
    (hm : ∀ i ∈ M, p.h < X.height i)
    (hw : ∀ i ∈ M, X.height i ≤ width (mapped f (D.addr i)))
    (ha : ∀ i ∈ M, p.η < X.height i → f (D.addr i).1 = z i)
    (hs : ∀ i ∈ M, Contains R (mapped f (D.addr i))) :
    Plan X p z R (bill X M) 0 0 (singles D f M) := by
  have h (i) (hi : i ∈ M) : Plan X p z R (bill X {i}) 0 0 {solo D f i} :=
    Plan.one (solo_good D (hm _ hi) (hw _ hi) (ha _ hi)) (hs _ hi) False.elim
  have hc : ∀ i ∈ M, ∀ j ∈ M, i ≠ j → ∀ e ∈ ({solo D f i} : Finset _),
      ∀ a ∈ ({solo D f j} : Finset _), e.Clear X a := by
    intro i _ j _ hn e he a ha
    rw [mem_singleton.mp he,mem_singleton.mp ha]
    intro t hi hj
    exact (D.sep i j hn (X.meet_of_active (solo_busy hi) (solo_busy hj))).mapped hf
  have hh := Plan.joinAll h hc
  have he : (fun x => ∑ i ∈ M, bill X {i} x) = bill X M := by
    funext x
    simp [bill]
  rw [he,sum_const_zero,sum_const_zero] at hh
  exact hh

def span (a w : ℚ) : Seg := (a,a+w)

theorem span_width (a w : ℚ) : width (span a w) = w := by simp [span,width]

theorem Family.stop (L : Family D) (z : ι → ℚ)
    (hr : Proper R) (hv : ∀ I ∈ F, Contains R I)
    (a : ℚ) : ∃ E, Plan X p z (span a (width R)) (L.ask F R) 0 (width R) E := by
  let f (x : ℚ) := a + (x-R.1)
  have hf : Monotone f := fun _ _ h => by unfold f; linarith
  have hm (i) (hi : i ∈ L.jobs F) := L.middle i (mem_filter.mp hi).1
  have hw (i) (_hi : i ∈ L.jobs F) : X.height i ≤ width (mapped f (D.addr i)) := by
    apply (D.size i).trans
    simp only [width,mapped,f]
    linarith
  have ha (i) (hi : i ∈ L.jobs F) (hl : p.η < X.height i) : f (D.addr i).1 = z i :=
    (hl.not_ge (hm _ hi).2).elim
  have hs (i) (hi : i ∈ L.jobs F) : Contains (span a (width R)) (mapped f (D.addr i)) := by
    obtain ⟨h1,h2⟩ := hv _ (mem_filter.mp hi).2
    simp only [Contains,span,width,mapped,f]
    constructor <;> linarith
  have hh : Plan X p z (span a (width R)) (L.pay F) 0 0 (singles D f (L.jobs F)) :=
    singles_plan D hf (fun i hi => (hm i hi).1) hw ha hs
  refine ⟨_,hh.weaken (Contains.refl _) le_rfl (fun i => le_add_of_nonneg_right
    (L.bits_nonneg hr i)) ?_⟩
  intro t
  unfold Family.ask
  rw [mass_add]
  linarith [L.bits_load hr t]

end
end DSA.Project
