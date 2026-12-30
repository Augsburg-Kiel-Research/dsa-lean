/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachineReach

@[expose] public section

/-!
# Numbering the component intervals

Filtering the input by membership fixes an order on the jobs of each
component. Repeated scans of the same component return exactly the
same list, so duplicate removal yields one record per component.
-/

namespace DSA.Machine.Boxing.Aux
open DSA.Box DSA.Box.Auxiliary

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {r : ι → ℕ}
    {rs : List ι} {i : ι} {τ : ℚ}

theorem mem_ordered (C : Label X rs.toFinset r) : i ∈ ordered rs C.val ↔ i ∈ C.val := by
  rw [ordered,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun hi => ⟨List.mem_toFinset.mp (component_of C.property hi).1,hi⟩⟩

theorem ordered_perm (C : Label X rs.toFinset r) (hr : rs.Nodup) :
    (ordered rs C.val).Perm C.val.toList := by
  apply (List.perm_ext_iff_of_nodup (hr.filter _) (Finset.nodup_toList _)).mpr
  exact fun _ => (mem_ordered C).trans Finset.mem_toList.symm

noncomputable def host (X : Instance ι) (S : Finset ι) (r : ι → ℕ) (i : ↥S) : Label X S r :=
  ⟨component X S r i,mem_components.mpr ⟨i,i.property,rfl⟩⟩

omit [DecidableEq ι] in
theorem host_eq {S : Finset ι} (i : ↥S) (C : Label X S r) :
    host X S r i = C ↔ i.val ∈ C.val := by
  constructor
  · rintro rfl
    exact component_self X r i.property
  · exact fun hi => Subtype.ext (component_of C.property hi).2

noncomputable def names (X : Instance ι) (rs : List ι) (r : ι → ℕ) :=
  (rs.attach.map (fun i => host X rs.toFinset r ⟨i.val,List.mem_toFinset.mpr i.property⟩)).dedup

theorem names_all (C : Label X rs.toFinset r) : C ∈ names X rs r := by
  obtain ⟨i,hi⟩ := component_nonempty C.property
  have hm := List.mem_toFinset.mp (component_of C.property hi).1
  exact List.mem_dedup.mpr (List.mem_map.mpr ⟨⟨i,hm⟩,List.mem_attach _ _,(host_eq _ _).mpr hi⟩)

def records (tag : ι ↪ ℕ) (C : Label X rs.toFinset r) :=
  (ordered rs C.val).map (item X tag)

theorem records_inj (tag : ι ↪ ℕ) :
    Function.Injective (records (X := X) (rs := rs) (r := r) tag) := by
  intro C D he
  have h : ordered rs C.val = ordered rs D.val :=
    (List.map_injective_iff.mpr (Layers.item_inj X tag)) he
  apply Subtype.ext
  ext j
  rw [← mem_ordered C,← mem_ordered D,h]

theorem allGroups_eq (X : Instance ι) (tag : ι ↪ ℕ) (r : ι → ℕ) (rs : List ι) :
    allGroups (Tiny.entries X tag rs r) = (names X rs r).map (records tag) := by
  rw [allGroups,names,← List.dedup_map_of_injective (records_inj tag),List.map_map,
    Tiny.entries,List.map_map]
  apply congrArg List.dedup
  symm
  refine (List.map_subtype (g := fun j => group (search X tag r rs j))
    (l := rs.attach) ?_).trans ?_
  · intro j hj
    exact (group_eq X tag r hj).symm
  · rw [List.unattach_attach]
    rfl

theorem records_ends (tag : ι ↪ ℕ) (C : Label X rs.toFinset r) (ht : 0 < τ) :
    (Layers.lo (records tag C),Layers.hi (records tag C)) =
    ((intervals X rs.toFinset r ht).start C,(intervals X rs.toFinset r ht).stop C) := by
  have hl := List.ne_nil_of_mem ((mem_ordered C).mpr (member_mem C))
  have hr := List.ne_nil_of_mem (Finset.mem_toList.mpr (member_mem C))
  let Y := onHulls X
  have hlo (t : ℚ) : Y.start (ordered rs C.val) ≤ t ↔ Y.start C.val.toList ≤ t := by
    rw [(endpoints_iff _ hl _).1,(endpoints_iff _ hr _).1]
    simp only [mem_ordered C,Finset.mem_toList]
  have hhi (t : ℚ) : t < Y.stop (ordered rs C.val) ↔ t < Y.stop C.val.toList := by
    rw [(endpoints_iff _ hl _).2,(endpoints_iff _ hr _).2]
    simp only [mem_ordered C,Finset.mem_toList]
  rw [records,Layers.endpoints]
  change (Y.start (ordered rs C.val),Y.stop (ordered rs C.val)) =
    (Y.start C.val.toList,Y.stop C.val.toList)
  exact Prod.ext (le_antisymm ((hlo _).mpr le_rfl) ((hlo _).mp le_rfl))
    (le_antisymm (le_of_not_gt fun h => (lt_irrefl _) ((hhi _).mp h))
      (le_of_not_gt fun h => (lt_irrefl _) ((hhi _).mpr h)))

end DSA.Machine.Boxing.Aux
