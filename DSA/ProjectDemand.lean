/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectPlan
public import DSA.ProjectDepth

@[expose] public section

namespace DSA.Project
open Finset
open scoped Classical
noncomputable section

/-! The demand passed to a call has two terms. A medium position
receives all requests at that position, and each tiny job contributes
its intersection length. Both terms split additively at clean cuts. -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι} {p : Params}
  {D : Layout X p} {z : ι → ℚ} {F A B T K : Finset Seg} {R I J : Seg}

theorem Layout.injOn_live (D : Layout X p) (t : ℚ) :
    Set.InjOn D.addr (X.live t : Set ι) := by
  intro i hi j hj he
  by_contra hn
  exact (D.sep i j hn (X.meet_of_active (X.mem_live.mp hi) (X.mem_live.mp hj))).neq
    (D.proper i) he

theorem Layout.portions_le (D : Layout X p) (hr : Proper R) (t : ℚ) :
    (∑ i ∈ X.live t, portion (D.addr i) R) ≤ width R := by
  have hp : ∀ I ∈ (X.live t).image D.addr, I.1 < I.2 := by
    intro I hm
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    exact D.proper i
  have hd : ∀ x, depth ((X.live t).image D.addr) x ≤ 1 := by
    intro x
    refine card_le_one.mpr ?_
    intro I hi J hj
    obtain ⟨hI,hi⟩ := mem_filter.mp hi
    obtain ⟨hJ,hj⟩ := mem_filter.mp hj
    obtain ⟨i,h1,rfl⟩ := mem_image.mp hI
    obtain ⟨j,h2,rfl⟩ := mem_image.mp hJ
    by_cases hn : i = j
    · rw [hn]
    exact ((D.sep _ _ hn (X.meet_of_active (X.mem_live.mp h1) (X.mem_live.mp h2))).no
      (overlap_of_point hi hj)).elim
  have hh := cumulative_sum hp hd (le_of_lt hr)
  rw [sum_image (D.injOn_live t), Nat.cast_one,one_mul] at hh
  exact hh

def bill (X : Instance ι) (M : Finset ι) (i : ι) := if i ∈ M then X.height i else 0

structure Family {X : Instance ι} {p : Params} (D : Layout X p) where
  M : Finset ι
  T : Finset ι
  middle : ∀ i ∈ M, p.h < X.height i ∧ X.height i ≤ p.η
  small : ∀ i ∈ T, X.height i ≤ p.h

namespace Family
variable (L : Family D)

def jobs (F : Finset Seg) := L.M.filter (fun i => D.addr i ∈ F)
def pay (F : Finset Seg) := bill X (L.jobs F)
def bits (R : Seg) (i : ι) := if i ∈ L.T then portion (D.addr i) R else 0
def ask (F : Finset Seg) (R : Seg) (i : ι) := L.pay F i + L.bits R i

omit [Fintype ι] in
theorem pay_nonneg (F : Finset Seg) (i : ι) : 0 ≤ L.pay F i := by
  unfold pay bill
  split
  · exact (X.pos _).le
  exact le_rfl

omit [Fintype ι] in
theorem bits_nonneg (hr : Proper R) (i : ι) : 0 ≤ L.bits R i := by
  unfold bits
  split
  · exact portion_nonneg _ hr
  exact le_rfl

omit [Fintype ι] in
theorem ask_nonneg (F : Finset Seg) (hr : Proper R) (i : ι) : 0 ≤ L.ask F R i :=
  add_nonneg (L.pay_nonneg _ _) (L.bits_nonneg hr _)

omit [Fintype ι] in
theorem no_bits {i : ι} (h : p.h < X.height i) (R : Seg) : L.bits R i = 0 :=
  ite_eq_right (fun hi => h.not_ge (L.small _ hi))

omit [Fintype ι] in
theorem ask_whole {i : ι} (h : p.h < X.height i)
    (hi : 0 < L.ask F R i) : i ∈ L.jobs F ∧ L.ask F R i = X.height i := by
  rw [ask,L.no_bits h,add_zero,pay,bill] at hi ⊢
  split at hi
  next hg => exact ⟨hg,ite_eq_left hg⟩
  exact (lt_irrefl _ hi).elim

theorem pay_mass (F : Finset Seg) (h : ∀ I ∈ F, Proper I) (t : ℚ) :
    mass X (L.pay F) t ≤ ∑ I ∈ F, width I := by
  rw [mass,pay]
  simp only [bill,← sum_filter]
  let S := (X.live t).filter fun i => i ∈ L.jobs F
  have hs : S.image D.addr ⊆ F := by
    intro I hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    exact (mem_filter.mp (mem_filter.mp hi).2).2
  calc
    _ ≤ ∑ i ∈ S, width (D.addr i) := sum_le_sum fun i _ => D.size i
    _ = ∑ I ∈ S.image D.addr, width I :=
      (sum_image ((D.injOn_live t).mono (show (S : Set ι) ⊆ (X.live t : Set ι) from
        fun _ hi => (mem_filter.mp hi).1))).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun I hi _ => (h _ hi).width.le)

omit [Fintype ι] in
theorem ask_le (hv : ∀ I ∈ F, Contains R I) (hr : Proper R) (i : ι) :
    L.ask F R i ≤ portion (D.addr i) R := by
  unfold ask pay bill
  split
  next hi =>
    obtain ⟨hi,hj⟩ := mem_filter.mp hi
    rw [L.no_bits (L.middle i hi).1,add_zero,(hv _ hj).portion_eq (D.proper i)]
    exact D.size i
  rw [zero_add,bits]
  split
  · exact le_rfl
  exact portion_nonneg _ hr

theorem ask_load (hv : ∀ I ∈ F, Contains R I) (hr : Proper R) (t : ℚ) :
    mass X (L.ask F R) t ≤ width R := by
  apply le_trans _ (D.portions_le hr t)
  exact sum_le_sum fun i _ => L.ask_le hv hr i

theorem bits_load (hr : Proper R) (t : ℚ) : mass X (L.bits R) t ≤ width R := by
  apply le_trans _ (D.portions_le hr t)
  refine sum_le_sum fun i _ => ?_
  unfold bits
  split
  · exact le_rfl
  exact portion_nonneg _ hr

omit [Fintype ι] in
theorem split_loss (ha : A ⊆ F) (hb : B ⊆ F) (hd : Disjoint A B) (R : Seg) (i : ι) :
    L.ask F R i = L.pay A i + L.ask (F \ (A ∪ B)) R i + L.pay B i := by
  have hh : L.pay F i = L.pay A i + L.pay (F \ (A ∪ B)) i + L.pay B i := by
    simp only [pay,bill,jobs,mem_filter,mem_sdiff,mem_union]
    by_cases hm : i ∈ L.M
    · by_cases hi : D.addr i ∈ A
      · simp [hm,hi,ha hi,disjoint_left.mp hd hi]
      by_cases hj : D.addr i ∈ B
      · simp [hm,hi,hj,hb hj]
      simp [hm,hi,hj]
    simp [hm]
  unfold ask
  rw [hh]
  ring

end Family

def within (F : Finset Seg) (I : Seg) := F.filter (Contains I)

theorem within_sub (F : Finset Seg) (I : Seg) : within F I ⊆ F := filter_subset ..

theorem within_fits (F : Finset Seg) (I : Seg) : ∀ J ∈ within F I, Contains I J :=
  fun _ hj => (mem_filter.mp hj).2

omit [Fintype ι] in
theorem Family.split_tiles {C : Finset ℚ} (L : Family D) (ht : Tiling R C T)
    (hv : ∀ I ∈ F, Contains R I) (hc : ∀ I ∈ F, ∀ x ∈ C, ¬ inside I x) (i : ι) :
    L.ask F R i = ∑ I ∈ T, L.ask (within F I) I i := by
  have hh : L.pay F i = ∑ I ∈ T, L.pay (within F I) i := by
    by_cases hm : i ∈ L.jobs F
    · obtain ⟨hi,hj⟩ := mem_filter.mp hm
      calc
        _ = portion (D.addr i) R := by
          rw [Family.pay,bill,ite_eq_left hm,(hv _ hj).portion_eq (D.proper i),
            D.exactSize i (L.middle i hi).2]
        _ = _ := by
          rw [← ht.portions]
          apply sum_congr rfl
          intro I hI
          simp only [Family.pay,bill,Family.jobs,within,mem_filter,hi,hj,true_and]
          split
          next hs =>
            rw [hs.portion_eq (D.proper i),D.exactSize i (L.middle i hi).2]
          next hs =>
            have ha : Apart (D.addr i) I :=
              by_contra fun hh => hs (ht.fit hI (hv _ hj) (hc _ hj) (not_apart hh))
            exact ha.empty (D.proper i) (ht.valid _ hI)
    rw [Family.pay,bill,ite_eq_right hm]
    symm
    apply sum_eq_zero
    intro I _
    apply ite_eq_right
    intro h
    obtain ⟨hi,hj⟩ := mem_filter.mp h
    exact hm (mem_filter.mpr ⟨hi,within_sub _ _ hj⟩)
  simp only [Family.ask,sum_add_distrib,hh]
  by_cases hi : i ∈ L.T <;> simp [Family.bits,hi,ht.portions]

omit [Fintype ι] in
theorem Family.tile_pay (L : Family D) (hr : Proper R) {i : ι}
    (hi : 0 < L.ask (within F R) R i) :
    Overlap (D.addr i) R ∧ X.height i ≤ p.η := by
  have hh := hi.trans_le (L.ask_le (within_fits _ _) hr _)
  refine ⟨portion_pos hh (D.proper i) hr,?_⟩
  rcases le_or_gt (X.height i) p.h with h|h
  · exact h.trans p.hη
  exact (L.middle i (mem_filter.mp (L.ask_whole h hi).1).1).2

end
end DSA.Project
