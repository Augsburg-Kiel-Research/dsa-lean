/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeFractional
public import DSA.ChangeReduction

@[expose] public section

/-!
# Paying for changes and stacking a strip of exceptions
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {X : Instance ι} {y : ι → ℝ} {S A : Finset ι}
    {w v : ι → ι → ℝ} {B H : ℝ} {i j : ι}


variable [Fintype ι] {W Z T : ℝ}

theorem pay (hy : X.Fits y H) (hH : 1 ≤ H) (hw : 0 < W) (hb : 0 ≤ B)
    (ht : 0 ≤ T) (hz : 0 ≤ Z) (h : Budget X y A (weight X y S W) B)
    (G : Strip X (univ \ A) T) (hl : ∀ t, total X (active X (univ \ A) t) ≤ Z) :
    Nonempty (Split X S W (H+B+W+T) Z) := by
  obtain ⟨z,hz',ha⟩ := clearance hy h.potential
  let f := fun i => if i ∈ A then z i else H+B+W+G.y i
  have above (i : ι) (hi : i ∉ A) : H+B+W ≤ f i ∧ f i+X.height i ≤ H+B+W+T := by
    have hh := G.bounds i (mem_sdiff.mpr ⟨mem_univ _,hi⟩)
    simp only [f,ite_eq_right hi]
    constructor <;> linarith
  have below (i : ι) (hi : i ∈ A) : 0 ≤ f i ∧ f i+X.height i ≤ H+B := by
    simpa [f,hi] using hz' i hi
  have arcs (i : ι) (hi : i ∈ A) (j : ι) (hj : j ∈ A) (hn : i ≠ j) (hm : X.Meet i j) :
      f i+X.height i+W*change S i j ≤ f j ∨ f j+X.height j+W*change S j i ≤ f i := by
    simp only [f,ite_eq_left hi,ite_eq_left hj]
    rcases hy.sep _ _ hn hm with he|he
    · exact Or.inl (ha i hi j hj ⟨hm,by linarith [X.height_pos i]⟩)
    · exact Or.inr (ha j hj i hi ⟨X.meet_symm hm,by linarith [X.height_pos j]⟩)
  have both (i : ι) (hi : i ∈ A) (j : ι) (hj : j ∈ A) (hn : i ≠ j) (hm : X.Meet i j) :
      Separate (f i) (X.height i) (f j) (X.height j) := by
    rcases arcs _ hi _ hj hn hm with he|he
    · exact Or.inl (by linarith [mul_nonneg hw.le (change_nonneg S i j)])
    · exact Or.inr (by linarith [mul_nonneg hw.le (change_nonneg S j i)])
  refine ⟨⟨by linarith,hz,hw,f,?_,?_,S ∩ A,inter_subset_left,?_,?_,?_,?_⟩⟩
  · intro i _
    by_cases hi : i ∈ A
    · exact ⟨(below _ hi).1,by linarith [(below _ hi).2]⟩
    · exact ⟨by linarith [(above _ hi).1],(above _ hi).2⟩
  · intro i _ j _ hn hm
    by_cases hi : i ∈ A
    · by_cases hj : j ∈ A
      · exact both i hi j hj hn hm
      · exact Or.inl (by linarith [(below _ hi).2,(above _ hj).1])
    · by_cases hj : j ∈ A
      · exact Or.inr (by linarith [(below _ hj).2,(above _ hi).1])
      · simp only [f,ite_eq_right hi,ite_eq_right hj]
        rcases G.sep i (mem_sdiff.mpr ⟨mem_univ _,hi⟩) j (mem_sdiff.mpr ⟨mem_univ _,hj⟩)
          hn hm with he|he
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
  · intro i hi
    have hh := below i (mem_inter.mp hi).2
    exact ⟨hh.1,by linarith [hh.2]⟩
  · exact fun i hi j hj => both i (mem_inter.mp hi).2 j (mem_inter.mp hj).2
  · intro i hi j hj hm
    obtain ⟨his,hi⟩ := mem_inter.mp hi
    by_cases hja : j ∈ A
    · have hn : i ≠ j := by rintro rfl; exact hj his
      simpa [change,bit,his,hj] using arcs i hi j hja hn hm
    · exact Or.inl (by linarith [(below _ hi).2,(above _ hja).1])
  · intro t
    apply le_trans _ (hl t)
    apply total_subset
    apply filter_subset_filter
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun ha => hn (mem_inter.mpr ⟨hi,ha⟩)⟩

/-- Lemma pathpay with zero overflow, for any classification of requests. -/
theorem pathpay (hy : X.Fits y H) (hH : 1 ≤ H) (hw : 0 < W) (hd : 0 ≤ B)
    (h : Budget X y univ (change S) B) :
    Nonempty (Split X S W (H+(B+1)*W) 0) := by
  let G : Strip X (univ \ univ) 0 := ⟨fun _ => 0,by simp,by simp⟩
  rw [show H+(B+1)*W = H+B*W+W+0 by ring]
  exact pay hy hH hw (mul_nonneg hd hw.le) le_rfl le_rfl (h.weighted hy hw.le) G
    (by simp [active,total])

end
end DSA.Batch.Change
