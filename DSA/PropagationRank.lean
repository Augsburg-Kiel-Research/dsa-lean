/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectDepth
public import DSA.Propagation

@[expose] public section

/-!
# Counting shallow pieces for real endpoints

Replace each distinct endpoint by its rank. The ranks preserve strict
interior membership at cuts and half-open depth at endpoints. The
positive-depth pieces of the partition are counted by their left
endpoints, so neither the number of pieces nor the directed distance
bound depends on the gaps between consecutive endpoints.
-/
namespace DSA.Project.RealDepth
open Finset
open scoped Classical
noncomputable section

abbrev Segment := ℝ × ℝ
variable {F S : Finset Segment} {I J : Segment} {x y : ℝ} {r j q : ℕ}

def cuts (F : Finset Segment) := F.image Prod.fst ∪ F.image Prod.snd
def live (F : Finset Segment) (t : ℝ) := F.filter fun I => I.1 ≤ t ∧ t < I.2
def crossing (I J : Segment) := J.1 < I.1 ∧ I.1 < J.2 ∨ J.1 < I.2 ∧ I.2 < J.2

inductive Reached (F S : Finset Segment) : ℕ → Segment → Prop
  | start {I : Segment} {r : ℕ} (h : I ∈ S) : Reached F S r I
  | step {I J : Segment} {r : ℕ} (h : Reached F S r I) (hj : J ∈ F)
      (ha : crossing I J) : Reached F S (r+1) J

def rank (F : Finset Segment) (x : ℝ) : ℚ := ((cuts F).filter (· ≤ x)).card
def encode (F : Finset Segment) (I : Segment) : Seg := (rank F I.1,rank F I.2)
def family (F : Finset Segment) := F.image (encode F)

theorem left (h : I ∈ F) : I.1 ∈ cuts F := mem_union_left _ (mem_image_of_mem _ h)
theorem right (h : I ∈ F) : I.2 ∈ cuts F := mem_union_right _ (mem_image_of_mem _ h)

theorem mono (F : Finset Segment) : Monotone (rank F) :=
  fun _ _ h => Nat.cast_le.mpr (card_le_card (fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans h⟩))

theorem lt (hy : y ∈ cuts F) (h : x < y) : rank F x < rank F y := by
  refine Nat.cast_lt.mpr (card_lt_card ⟨fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans h.le⟩,?_⟩)
  intro hs
  exact h.not_ge (mem_filter.mp (hs (mem_filter.mpr ⟨hy,le_rfl⟩))).2

theorem inj (F : Finset Segment) : Set.InjOn (rank F) (cuts F) := by
  intro x hx y hy he
  exact le_antisymm (le_of_not_gt fun h => (lt hx h).ne he.symm)
    (le_of_not_gt fun h => (lt hy h).ne he)

theorem enc_inj (F : Finset Segment) : Set.InjOn (encode F) F := by
  intro I hi J hj he
  exact Prod.ext (inj F (left hi) (left hj) (congrArg Prod.fst he))
    (inj F (right hi) (right hj) (congrArg Prod.snd he))

theorem at_cut (F : Finset Segment) (x : ℝ) : depth (family F) (rank F x) = (live F x).card := by
  have he : (family F).filter (fun I => covers I (rank F x)) = (live F x).image (encode F) := by
    ext J
    constructor
    · intro hj
      obtain ⟨hj,hc⟩ := mem_filter.mp hj
      obtain ⟨I,hi,rfl⟩ := mem_image.mp hj
      exact mem_image.mpr ⟨I,mem_filter.mpr ⟨hi,le_of_not_gt (fun h => (lt (left hi) h).not_ge hc.1),
        lt_of_not_ge (fun h => hc.2.not_ge (mono F h))⟩,rfl⟩
    · intro hj
      obtain ⟨I,hi,rfl⟩ := mem_image.mp hj
      obtain ⟨hi,hl,hr⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_image_of_mem _ hi,mono F hl,lt (right hi) hr⟩
  rw [depth,he]
  exact card_image_of_injOn ((enc_inj F).mono (show (live F x : Set Segment) ⊆ F from
    fun _ hi => (mem_filter.mp hi).1))

theorem valid (hp : ∀ I ∈ F, I.1 < I.2) (hd : ∀ x, (live F x).card ≤ q) :
    Valid (family F) 0 (cuts F).card q := by
  constructor
  · intro J hj
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hj
    exact ⟨Nat.cast_nonneg _,lt (right hi) (hp I hi),Nat.cast_le.mpr (card_le_card (filter_subset _ _))⟩
  intro t
  let L := (family F).filter (fun J => covers J t)
  by_cases hn : L.Nonempty
  · obtain ⟨K,hk,hm⟩ := exists_max_image L Prod.fst hn
    obtain ⟨hk,hh⟩ := mem_filter.mp hk
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hk
    have hu : depth (family F) t ≤ depth (family F) (rank F I.1) := by
      refine card_le_card (fun J hj => mem_filter.mpr ⟨(mem_filter.mp hj).1,hm J hj,?_⟩)
      exact hh.1.trans_lt (mem_filter.mp hj).2.2
    exact hu.trans ((at_cut ..).le.trans (hd _))
  change L.card ≤ q
  simp [not_nonempty_iff_eq_empty.mp hn]

theorem transport (hs : S ⊆ F) (hr : Reached F S r I) :
    I ∈ F ∧ encode F I ∈ ball (family F) (S.image (encode F)) r := by
  induction hr with
  | start h => exact ⟨hs h,ball_start _ _ _ (mem_image_of_mem _ h)⟩
  | step h hj ha ih =>
    refine ⟨hj,grow ih.2 (mem_image_of_mem _ hj) ?_⟩
    rcases ha with ha|ha
    · exact .inl ⟨lt (left ih.1) ha.1,lt (right hj) ha.2⟩
    · exact .inr ⟨lt (right ih.1) ha.1,lt (right hj) ha.2⟩

theorem ranked_cut (hx : x ∈ cuts F) : rank F x ∈ endpoints (family F) := by
  rcases mem_union.mp hx with hx|hx <;> obtain ⟨I,hi,rfl⟩ := mem_image.mp hx
  · exact mem_union_left _ (mem_image.mpr ⟨_,mem_image_of_mem _ hi,rfl⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨_,mem_image_of_mem _ hi,rfl⟩)

end
end DSA.Project.RealDepth
