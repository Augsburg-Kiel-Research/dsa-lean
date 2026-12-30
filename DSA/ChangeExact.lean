/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangePath

@[expose] public section

/-!
# Exact price of preserving the pairwise orders

The maximum ending at a vertex is attained by a path. Taking that
maximum as the new bottom allows both downward and upward moves.
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {X : Instance ι} {y : ι → ℝ} {S A : Finset ι}
    {w v : ι → ι → ℝ} {B H : ℝ} {i j : ι}


theorem longest (X : Instance ι) (y : ι → ℝ) (A : Finset ι) (w : ι → ι → ℝ) :
    ∀ i ∈ A, ∃ d, Path X y A w i d ∧ ∀ c, Path X y A w i c → c ≤ d := by
  let lower (i : ι) := A.filter fun j => y j < y i
  suffices ∀ n : ℕ, ∀ i ∈ A, (lower i).card < n →
      ∃ d, Path X y A w i d ∧ ∀ c, Path X y A w i c → c ≤ d from
    fun i hi => this _ i hi (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro i hi h; omega
  | succ n ih =>
    intro i hi h
    let V := A.filter fun j => Arc X y j i
    have aux (j : ι) (hj : j ∈ V) :
        ∃ d, Path X y A w j d ∧ ∀ c, Path X y A w j c → c ≤ d := by
      obtain ⟨hj,ha⟩ := mem_filter.mp hj
      have hh : lower j ⊂ lower i := by
        refine ⟨?_,fun h => (lt_irrefl (y j)) (mem_filter.mp
          (h (mem_filter.mpr ⟨hj,ha.2⟩))).2⟩
        intro k hk
        obtain ⟨hk,hl⟩ := mem_filter.mp hk
        exact mem_filter.mpr ⟨hk,hl.trans ha.2⟩
      exact ih j hj ((card_lt_card hh).trans_le (Nat.le_of_lt_succ h))
    choose! d hd hm using aux
    let C := insert 0 (V.image fun j => d j + w j i)
    have h0 : 0 ∈ C := mem_insert_self _ _
    let v := C.max' ⟨0,h0⟩
    refine ⟨v,?_,?_⟩
    · have hv : v ∈ C := max'_mem _ _
      rcases mem_insert.mp hv with he|hv
      · rw [he]; exact Path.start hi
      obtain ⟨j,hj,he⟩ := mem_image.mp hv
      rw [← he]
      exact Path.step (hd _ hj) hi (mem_filter.mp hj).2
    · intro c hc
      cases hc with
      | start => exact le_max' C 0 h0
      | @step j _ c hp _ ha =>
        have hj : j ∈ V := mem_filter.mpr ⟨hp.mem,ha⟩
        exact (add_le_add_left (hm j hj c hp) _).trans
          (le_max' C _ (mem_insert_of_mem (mem_image_of_mem _ hj)))

variable [Fintype ι]

def price (X : Instance ι) (S : Finset ι) (W : ℝ) (i j : ι) :=
  X.height i + W * change S i j

def Ordered (X : Instance ι) (S : Finset ι) (y : ι → ℝ) (W H : ℝ) :=
  ∃ z, X.Fits z H ∧ ∀ i j, Arc X y i j → z i + price X S W i j ≤ z j

def values (X : Instance ι) (S : Finset ι) (y : ι → ℝ) (W : ℝ) :=
  insert 0 {h : ℝ | ∃ i d, Path X y univ (price X S W) i d ∧ h = d + X.height i}

theorem exact_price (hy : X.Fits y H) {W : ℝ} (hw : 0 ≤ W) :
    ∃ B, IsGreatest (values X S y W) B ∧ IsLeast {C | Ordered X S y W C} B := by
  choose! d hd hm using longest X y univ (price X S W)
  let C := insert 0 (univ.image fun i => d i + X.height i)
  have h0 : 0 ∈ C := mem_insert_self _ _
  let B := C.max' ⟨0,h0⟩
  have hn : 0 ≤ B := le_max' C 0 h0
  have ht (i : ι) : d i + X.height i ≤ B :=
    le_max' C _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))
  have hb (i : ι) : 0 ≤ d i := hm _ (mem_univ i) _ (Path.start (mem_univ _))
  have ha (i j : ι) (h : Arc X y i j) : d i + price X S W i j ≤ d j :=
    hm _ (mem_univ _) _ (Path.step (hd i (mem_univ i)) (mem_univ _) h)
  have hs (i j : ι) (h : Arc X y i j) : d i + X.height i ≤ d j := by
    have := ha i j h
    unfold price at this
    linarith [mul_nonneg hw (change_nonneg S i j)]
  have fit : X.Fits d B := by
    refine ⟨hn,hb,ht,?_⟩
    intro i j hne h
    rcases hy.sep _ _ hne h with hi|hj
    · exact Or.inl (hs i j ⟨h,by linarith [X.height_pos i]⟩)
    · exact Or.inr (hs j i ⟨X.meet_symm h,by linarith [X.height_pos j]⟩)
  have hv : B ∈ values X S y W := by
    have hh : B ∈ C := max'_mem _ _
    rcases mem_insert.mp hh with he|hh
    · exact Or.inl he
    obtain ⟨i,hi,he⟩ := mem_image.mp hh
    exact Or.inr ⟨i,d i,hd _ hi,he.symm⟩
  refine ⟨B,⟨hv,?_⟩,⟨⟨d,fit,ha⟩,?_⟩⟩
  · rintro b (rfl|⟨i,c,hp,rfl⟩)
    · exact hn
    · exact (add_le_add_left (hm _ (mem_univ i) _ hp) _).trans (ht i)
  · rintro b ⟨z,hz,hz'⟩
    rcases hv with he|⟨i,c,hp,he⟩
    · exact he.trans_le hz.nonneg
    · have bound : ∀ i c, Path X y univ (price X S W) i c → c ≤ z i := by
        intro j r hr
        induction hr with
        | start => exact hz.bottom _
        | step _ _ h ih => exact (add_le_add_left ih _).trans (hz' _ _ h)
      exact he.trans_le ((add_le_add_left (bound _ _ hp) _).trans (hz.top i))

end
end DSA.Batch.Change
