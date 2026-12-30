/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityScore

@[expose] public section

namespace DSA.Hardness.Arity
open Finset

variable {R S B C : Finset ℕ} {x y : ℕ}

theorem score_blue (h : B ⊆ C) (R : Finset ℕ) : score R B ≤ score R C := by
  apply score_rel
  intro x _ y _ ne eq
  apply ne
  ext t
  simp only [mem_bucket]
  have e := Finset.ext_iff.mp eq t
  simp only [mem_bucket] at e
  by_cases ht : t ∈ B
  · simpa only [ht,h ht,true_and] using (show (t ∈ C ∧ t < x) ↔ t ∈ C ∧ t < y from e)
  · simp [ht]

theorem score_mono (h : R ⊆ S) (k : B ⊆ C) : score R B ≤ score S C :=
  (score_red h B).trans (score_blue k S)

theorem score_red_insert (x : ℕ) (R B : Finset ℕ) :
    score (insert x R) B ≤ score R B + 1 := by
  unfold score
  rw [image_insert]
  exact card_insert_le _ _

private theorem project (hz : x ∉ B) (t : ℕ) :
    (bucket (insert x B) t).erase x = bucket B t := by
  ext a
  by_cases e : a = x
  · simp [e,mem_bucket,hz]
  · simp [mem_bucket,e]

private theorem left_bucket (l : y ≤ x) :
    bucket (insert x B) y = bucket B y := by
  ext t
  by_cases e : t = x
  · simp [e,mem_bucket,Nat.not_lt.mpr l]
  · simp [mem_bucket,e]

private theorem right_bucket (l : x < y) :
    bucket (insert x B) y = insert x (bucket B y) := by
  ext t
  by_cases e : t = x
  · simp [e,mem_bucket,l]
  · simp [mem_bucket,e]

theorem bucket_mono (B : Finset ℕ) (h : x ≤ y) : bucket B x ⊆ bucket B y :=
  fun _ ht => mem_bucket.mpr ⟨(mem_bucket.mp ht).1, (mem_bucket.mp ht).2.trans_le h⟩

private theorem project_inj (hz : x ∉ B) (R : Finset ℕ) :
    Set.InjOn (fun s : Finset ℕ => s.erase x)
      ↑((R.image (bucket (insert x B))).erase (bucket B x)) := by
  intro u hu v hv e
  obtain ⟨hne,hu⟩ := mem_erase.mp hu
  obtain ⟨hne',hv⟩ := mem_erase.mp hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  obtain ⟨j,_,rfl⟩ := mem_image.mp hv
  dsimp only at e
  rw [project hz,project hz] at e
  rcases le_or_gt i x with l|l <;> rcases le_or_gt j x with m|m
  · rwa [left_bucket l,left_bucket m]
  · exact (hne ((left_bucket l).trans (Subset.antisymm (bucket_mono B l)
      ((bucket_mono B m.le).trans e.symm.subset)))).elim
  · exact (hne' ((left_bucket m).trans (Subset.antisymm (bucket_mono B m)
      ((bucket_mono B l.le).trans e.subset)))).elim
  · rw [right_bucket l,right_bucket m,e]

theorem score_blue_insert (x : ℕ) (R B : Finset ℕ) :
    score R (insert x B) ≤ score R B + 1 := by
  by_cases hz : x ∈ B
  · rw [insert_eq_of_mem hz]
    omega
  have le : ((R.image (bucket (insert x B))).erase (bucket B x)).card ≤ score R B := by
    refine card_le_card_of_injOn _ ?_ (project_inj hz R)
    intro w hw
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (mem_erase.mp hw).2
    exact mem_image.mpr ⟨_,ht,(project hz t).symm⟩
  rw [card_erase_eq_ite] at le
  unfold score at *
  split at le <;> omega

/-- Inserting a blue start between two members of a run splits it. -/
theorem split_run {z : ℕ} (hx : x ∈ R) (hy : y ∈ R) (e : bucket B x = bucket B y)
    (l : x < z) (u : z < y) : score R B + 1 ≤ score R (insert z B) := by
  have hz : z ∉ B := by
    intro h
    have m : z ∈ bucket B y := mem_bucket.mpr ⟨h,u⟩
    rw [← e] at m
    exact l.asymm (mem_bucket.mp m).2
  let T := R.image (bucket (insert z B))
  let f := fun s : Finset ℕ => s.erase z
  have h : T.image f = R.image (bucket B) := by
    unfold T
    rw [image_image]
    exact image_congr (fun t _ => project hz t)
  have hn : ¬ Set.InjOn f ↑T := by
    intro hi
    have eq := hi (mem_image_of_mem (bucket (insert z B)) hx)
      (mem_image_of_mem (bucket (insert z B)) hy)
      (show (bucket (insert z B) x).erase z = (bucket (insert z B) y).erase z by
        rw [project hz,project hz,e])
    have m : z ∈ bucket (insert z B) y := mem_bucket.mpr ⟨mem_insert_self _ _,u⟩
    rw [← eq] at m
    exact l.asymm (mem_bucket.mp m).2
  have lt : (T.image f).card < T.card :=
    lt_of_le_of_ne card_image_le fun eq => hn (injOn_of_card_image_eq eq)
  rw [h] at lt
  exact lt

def Quiet (l u : ℕ) (R : Finset ℕ) := ∀ t ∈ R, t < l ∨ u ≤ t

variable {l u p q t : ℕ}

theorem Quiet.same (h : Quiet l u B) (hx : x ∈ Ico l u) (hy : y ∈ Ico l u) :
    bucket B x = bucket B y := by
  ext i
  have := mem_Ico.mp hx
  have := mem_Ico.mp hy
  simp only [mem_bucket]
  by_cases hi : i ∈ B
  · have := h i hi
    simp only [hi,true_and]
    omega
  · simp [hi]

theorem slide_red (R : Finset ℕ) (h : Quiet l u B)
    (hx : x ∈ Ico l u) (hy : y ∈ Ico l u) :
    score (insert x R) B = score (insert y R) B := by
  unfold score
  rw [image_insert,image_insert,h.same hx hy]

theorem slide_blue (B : Finset ℕ) (h : Quiet l u R)
    (hx : x ∈ Ico l u) (hy : y ∈ Ico l u) (hy' : y ∉ B) :
    score R (insert x B) ≤ score R (insert y B) := by
  apply score_rel
  intro i hi j hj ne eq
  apply ne
  have old := congrArg (fun s : Finset ℕ => s.erase y) eq
  rw [project hy',project hy'] at old
  have := mem_Ico.mp hx
  have := mem_Ico.mp hy
  have ih := h i hi
  have jh := h j hj
  have cond := Finset.ext_iff.mp eq y
  simp only [mem_bucket, mem_insert_self, true_and] at cond
  by_cases ii : i < l
  · rw [left_bucket (show i ≤ x by omega),left_bucket (show j ≤ x by omega),old]
  · rw [right_bucket (show x < i by omega),right_bucket (show x < j by omega),old]

theorem replace_red (h : Quiet l u B) (hx : x ∈ Ico l u)
    (hp : p ∈ Ico l u) (ht : t ∈ Ico l u) (h₁ : p < q) (h₂ : q < t) (R : Finset ℕ) :
    score (insert x R) B + 1 ≤ score (insert p (insert t R)) (insert q B) := by
  rw [slide_red R h hx hp]
  exact (Nat.add_le_add_right
    (score_red (insert_subset_insert p (subset_insert t R)) B) 1).trans
    (split_run (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
      (h.same hp ht) h₁ h₂)

theorem replace_blue (h : Quiet l u R) (k : Quiet l u B) (hx : x ∈ Ico l u)
    (hp : p ∈ Ico l u) (ht : t ∈ Ico l u) (h₁ : p < q) (h₂ : q < t) :
    score R (insert x B) + 1 ≤ score (insert q R) (insert p (insert t B)) := by
  have lp := mem_Ico.mp hp
  have ut := mem_Ico.mp ht
  have e : p ∉ B := fun m => by have := k p m; omega
  have old := (slide_blue B h hx hp e).trans
    (score_blue (insert_subset_insert p (subset_insert t B)) R)
  have miss : bucket (insert p (insert t B)) q ∉ R.image (bucket (insert p (insert t B))) := by
    intro m
    obtain ⟨i,hi,he⟩ := mem_image.mp m
    have := h i hi
    have e₁ := Finset.ext_iff.mp he p
    have e₂ := Finset.ext_iff.mp he t
    simp [mem_bucket,h₁,h₂.not_gt] at e₁ e₂
    omega
  unfold score at *
  rw [image_insert,card_insert_of_notMem miss]
  exact Nat.add_le_add_right old _

end DSA.Hardness.Arity
