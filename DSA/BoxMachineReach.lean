/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachineFlood

@[expose] public section

/-!
# Correctness of the component scan

A newly selected record has a path from the seed. Conversely closure
under all same-row overlaps gives every endpoint of such a path.
The final filter also specifies the order used by the local packer.
-/

namespace DSA.Machine.Boxing.Aux
open DSA.Box DSA.Box.Auxiliary DSA.Machine.Tiny

variable {ι : Type} (X : Instance ι) (tag : ι ↪ ℕ) (r : ι → ℕ) {rs : List ι} {i j : ι}

def entry (i : ι) : Entry := (item X tag i,r i)

def search (rs : List ι) (i : ι) : Search := (Tiny.entries X tag rs r,entry X tag r i)

theorem entry_inj : Function.Injective (entry X tag r) :=
  fun _ _ he => Layers.item_inj X tag (congrArg Prod.fst he)

theorem adjacent_iff :
    adjacent (entry X tag r j) (entry X tag r i) = true ↔ r i = r j ∧ X.Meet i j := by
  simp only [adjacent,entry,meet,item,Instance.Meet,Bool.and_eq_true]
  constructor
  · exact fun ⟨a,b,c⟩ => ⟨of_decide_eq_true a,of_decide_eq_true b,of_decide_eq_true c⟩
  · exact fun ⟨a,b,c⟩ => ⟨decide_eq_true a,decide_eq_true b,decide_eq_true c⟩

variable [DecidableEq ι]

theorem sound (rs : List ι) (i : ι) (n : ℕ) {e : Entry}
    (he : e ∈ visit (search X tag r rs i) n) :
    ∃ j ∈ component X rs.toFinset r i, entry X tag r j = e := by
  induction n generalizing e with
  | zero => contradiction
  | succ n ih =>
    rw [visit_succ] at he
    obtain ⟨hm,hk⟩ := List.mem_filter.mp he
    change e ∈ rs.map (entry X tag r) at hm
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    refine ⟨j,mem_component.mpr ⟨List.mem_toFinset.mpr hj,?_⟩,rfl⟩
    simp only [marked,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at hk
    rcases hk with h | ⟨a,ha,hadj⟩
    · have hji : j = i := entry_inj X tag r h
      rw [hji]
      exact Relation.ReflTransGen.refl
    · obtain ⟨k,hk,rfl⟩ := ih ha
      obtain ⟨hm,hc⟩ := mem_component.mp hk
      exact Relation.ReflTransGen.tail hc ⟨hm,List.mem_toFinset.mpr hj,
        (adjacent_iff X tag r).mp hadj⟩

theorem complete (hi : i ∈ rs) (hc : connected X rs.toFinset r i j) :
    entry X tag r j ∈ flood (search X tag r rs i) := by
  unfold connected at hc
  induction hc with
  | refl =>
    apply closed
    apply List.mem_filter.mpr
    refine ⟨List.mem_map_of_mem hi,?_⟩
    simp [marked,search]
  | tail _ hl ih =>
    apply closed
    apply List.mem_filter.mpr
    refine ⟨List.mem_map_of_mem (List.mem_toFinset.mp hl.2.1),?_⟩
    rw [marked,Bool.or_eq_true]
    exact Or.inr (List.any_eq_true.mpr
      ⟨_,ih,(adjacent_iff X tag r).mpr hl.2.2⟩)

theorem mem_flood (hi : i ∈ rs) :
    entry X tag r j ∈ flood (search X tag r rs i) ↔ j ∈ component X rs.toFinset r i := by
  constructor
  · intro hm
    obtain ⟨k,hk,he⟩ := sound X tag r rs i _ hm
    exact entry_inj X tag r he ▸ hk
  · exact fun hm => complete X tag r hi (mem_component.mp hm).2

def ordered (rs : List ι) (C : Finset ι) := rs.filter fun j => decide (j ∈ C)

theorem group_eq (hi : i ∈ rs) :
    group (search X tag r rs i) =
      (ordered rs (component X rs.toFinset r i)).map (item X tag) := by
  let p := search X tag r rs i
  let keep := marked p.2 (visit p p.1.length)
  have he : flood p = (rs.map (entry X tag r)).filter keep := visit_succ p p.1.length
  have hk : (rs.map (entry X tag r)).filter keep =
      (ordered rs (component X rs.toFinset r i)).map (entry X tag r) := by
    rw [List.filter_map,ordered]
    apply congrArg (List.map _)
    apply List.filter_congr
    intro j hj
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,← mem_flood X tag r hi]
    change keep (entry X tag r j) = true ↔ entry X tag r j ∈ flood p
    rw [he,List.mem_filter]
    exact ⟨fun h => ⟨List.mem_map_of_mem hj,h⟩,fun h => h.2⟩
  change (flood p).map Prod.fst = _
  rw [he,hk,List.map_map]
  rfl

end DSA.Machine.Boxing.Aux
