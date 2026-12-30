/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueChainTape

@[expose] public section

/-!
# Minimum number of queues at a fixed cutoff

Apply this computation to the requests of height at most the cutoff.
The rank counts strict containments below a request in a longest
same-height chain. A strict chain needs a different label at every
position. We take ranks in reverse order, which has the same optimum.
-/
namespace DSA.Queue.Minimum
open Machine Machine.Boxing Finset
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {xs : Chain} {i j : Item} {q : ℚ} {κ : Type} [DecidableEq κ]

abbrev height (i : Item) := i.1.2.2
def level (xs : Chain) (q : ℚ) := xs.filter fun i => decide (height i = q)
def label (xs : Chain) (i : Item) := (height i, rank (level xs (height i)) i)

def Legal (xs : Chain) (f : Item → κ) :=
  ∀ i ∈ xs, ∀ j ∈ xs, f i = f j →
    height i = height j ∧ (i.1.1 < j.1.1 → i.1.2.1 ≤ j.1.2.1)

theorem legal (xs : Chain) : Legal xs (label xs) := by
  intro i _ j hj he
  obtain ⟨ha,hb⟩ := Prod.mk.inj he
  refine ⟨ha,fun hij => le_of_not_gt fun hji => ?_⟩
  rw [ha] at hb
  have hh : j ∈ level xs (height j) := by simp [level,hj]
  exact (rank_step (i:=i) ⟨hij,hji⟩ hh).ne hb.symm

def width (xs : Chain) (q : ℚ) := (longest (level xs q)).length

theorem rank_lt (hi : i ∈ xs) : (label xs i).2 < width xs (height i) := by
  let ys := level xs (height i)
  obtain ⟨hg,hs,hh⟩ := (paths_valid ys).inner_spec i
  have he : i ∈ ys := by simp [ys,level,hi]
  exact (longest_spec ys).2.2 _ (List.cons_subset.mpr ⟨he,hs⟩) (List.pairwise_cons.mpr ⟨hh,hg⟩)

def count (xs : Chain) := ∑ q ∈ (xs.map height).toFinset, width xs q

def colors (xs : Chain) (f : Item → κ) := (xs.map f).toFinset

theorem upper (xs : Chain) : (colors xs (label xs)).card ≤ count xs := by
  let H := (xs.map height).toFinset
  let B (q : ℚ) := (range (width xs q)).image (fun i => (q,i))
  have sub : colors xs (label xs) ⊆ H.biUnion B := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    exact mem_biUnion.mpr ⟨height i,List.mem_toFinset.mpr (List.mem_map_of_mem hi),
      mem_image.mpr ⟨_,mem_range.mpr (rank_lt hi),rfl⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum ?_))
  intro q _
  exact card_image_le.trans (card_range _).le

theorem in_level (hi : i ∈ longest (level xs q)) : i ∈ xs ∧ height i = q := by
  simpa [level] using (longest_spec _).2.1 hi

theorem lower {f : Item → κ} (hf : Legal xs f) : count xs ≤ (colors xs f).card := by
  let H := (xs.map height).toFinset
  let B (q : ℚ) := colors (longest (level xs q)) f
  have sub : H.biUnion B ⊆ colors xs f := by
    intro k hk
    obtain ⟨q,_,h⟩ := mem_biUnion.mp hk
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (in_level hi).1)
  have hd : (H : Set ℚ).PairwiseDisjoint B := by
    intro q _ r _ hne
    refine Finset.disjoint_left.mpr ?_
    intro k hq hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    obtain ⟨j,hj,hji⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
    have h := (hf _ (in_level hj).1 _ (in_level hi).1 hji).1
    exact hne ((in_level hi).2.symm.trans (h.symm.trans (in_level hj).2))
  refine le_trans ?_ (card_le_card sub)
  rw [card_biUnion hd]
  refine sum_le_sum ?_
  intro q _
  have hn : ((longest (level xs q)).map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    refine (longest_spec _).1.imp_of_mem ?_
    intro i j hi hj hij h
    exact hij.2.not_ge ((hf i (in_level hi).1 j (in_level hj).1 h).2 hij.1)
  unfold B colors
  rw [List.toFinset_card_of_nodup hn,List.length_map]
  exact le_rfl

theorem minimum (xs : Chain) :
    Legal xs (label xs) ∧ (colors xs (label xs)).card = count xs ∧
    ∀ f : Item → κ, Legal xs f → count xs ≤ (colors xs f).card :=
  ⟨legal xs,le_antisymm (upper xs) (lower (legal xs)),fun _ hf => lower hf⟩

theorem label_time : ComputableInPolyTime (fun xs : Chain => xs.map (label xs))
    chainCode (encList (encProd encRat encUnary)) := by
  have hh : ComputableInPolyTime height itemCode encRat :=
    (id' (encIn:=itemCode)).fst'.snd'.snd'
  have hu := fst chainCode itemCode
  have hi := snd chainCode itemCode
  have he := decide_eq' (hh.comp (snd itemCode itemCode)) (hh.comp (fst _ _))
  have hl := filterWith he hi hu
  exact mapWith ((hh.comp hi).prod (rank_time.comp (hl.prod hi))) id' id'

end DSA.Queue.Minimum
