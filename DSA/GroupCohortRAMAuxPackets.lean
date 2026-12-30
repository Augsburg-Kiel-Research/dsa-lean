/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxIntervals
public import DSA.GroupCohortRAMOrdinary

@[expose] public section

namespace DSA.RAM.Grouping.AuxCatalogue
open Exact Exact.Term
open scoped DSA.RAM.Block
open Box Box.Auxiliary

variable {ι : Type} {X : Instance ι} {S : Finset ι} {r : ι → ℕ}
    {i j k : ι} {xs ys zs : List ι}


/-! Each connected component of a row is consecutive in lexicographic
order by row and start. A packet carries the *actual* list order used
by the RAM, including its tie breaking. -/

def Earlier (X : Instance ι) (r : ι → ℕ) (i j : ι) :=
  r i < r j ∨ r i = r j ∧ X.start i ≤ X.start j

theorem Earlier.le (h : Earlier X r i j) : r i ≤ r j :=
  h.elim LT.lt.le (fun e => e.1.le)

theorem Earlier.start (h : Earlier X r i j) (hr : r i = r j) : X.start i ≤ X.start j :=
  (h.resolve_left (not_lt.mpr hr.ge)).2

structure Packet (X : Instance ι) (S : Finset ι) (r : ι → ℕ) where
  label : Label X S r
  members : List ι
  perm : members.Perm label.val.toList
  order : members.Pairwise (Earlier X r)

variable {C : Label X S r} {p q : Packet X S r} {ps : List (Packet X S r)}

theorem Packet.mem (p : Packet X S r) : i ∈ p.members ↔ i ∈ p.label.val :=
  p.perm.mem_iff.trans Finset.mem_toList

theorem Packet.nodup (p : Packet X S r) : p.members.Nodup :=
  p.perm.nodup_iff.mpr (Finset.nodup_toList _)

theorem Packet.ne (p : Packet X S r) : p.members ≠ [] :=
  List.ne_nil_of_mem (p.mem.mpr (member_mem _))

theorem Packet.pos (p : Packet X S r) : 0 < p.members.length :=
  List.length_pos_iff.mpr p.ne

theorem Packet.row (p : Packet X S r) (hi : i ∈ p.members) (hj : j ∈ p.members) : r i = r j :=
  component_row p.label.property (p.mem.mp hi) (p.mem.mp hj)

theorem between (hi : i ∈ C.val) (hk : k ∈ C.val) (hj : j ∈ S)
    (h₁ : Earlier X r i j) (h₂ : Earlier X r j k) : j ∈ C.val := by
  have he := component_row C.property hi hk
  have h₁' := h₁.le
  have h₂' := h₂.le
  have hr : r i = r j := by omega
  have hl := h₁.start hr
  have ht := (h₂.start (hr.symm.trans he)).trans_lt (X.valid k)
  obtain ⟨a,ha,ha'⟩ := (component_hull C.property (X.start j)).mp
    ((hull_iff _ _ _).mpr ⟨⟨_,Finset.mem_toList.mpr hi,hl⟩,⟨_,Finset.mem_toList.mpr hk,ht⟩⟩)
  have hc := join_if_meet C.property (mem_components.mpr ⟨j,hj,rfl⟩) ha
    (component_self X r hj) ((component_row C.property ha hi).trans hr)
    (X.meet_of_active ha' ⟨le_rfl,X.valid j⟩)
  rw [hc]
  exact component_self X r hj

theorem split (C : Label X S r) (ys : List ι) :
    ∃ xs zs, xs ++ zs = ys ∧ (∀ i ∈ xs, i ∈ C.val) ∧
      ∀ j js, zs = j :: js → j ∉ C.val := by
  induction ys with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons a ys ih =>
    by_cases h : a ∈ C.val
    · obtain ⟨xs,zs,he,hx,hz⟩ := ih
      exact ⟨a::xs,zs,by simp [he],by simpa [h] using hx,hz⟩
    · exact ⟨[],a::ys,rfl,by simp,by simp [h]⟩

def Closed (X : Instance ι) (S : Finset ι) (r : ι → ℕ) (ys : List ι) :=
  ∀ i ∈ ys, i ∈ S ∧ ∀ j ∈ component X S r i, j ∈ ys

theorem packets (h : ys.Pairwise (Earlier X r)) (hd : ys.Nodup) (hs : Closed X S r ys) :
    ∃ ps : List (Packet X S r), ps.flatMap Packet.members = ys := by
  induction ys using WellFounded.induction (measure (List.length (α := ι))).wf with
  | h ys ih =>
    cases ys with
    | nil => exact ⟨[],rfl⟩
    | cons a ys =>
      have ha := hs a (List.mem_cons_self ..)
      let C : Label X S r := ⟨component X S r a,mem_components.mpr ⟨a,ha.1,rfl⟩⟩
      have ha' : a ∈ C.val := component_self X r ha.1
      obtain ⟨xs,zs,he,hx,hz⟩ := split C ys
      subst ys
      rw [← List.cons_append] at h hd hs
      have hh := List.pairwise_append.mp h
      have ht := List.nodup_append.mp hd
      have hn (k : ι) (hk : k ∈ zs) : k ∉ C.val := by
        intro hk'
        cases zs with
        | nil => simp at hk
        | cons j js =>
          apply hz j js rfl
          rcases List.mem_cons.mp hk with rfl|hk
          · exact hk'
          · have hj : j ∈ (a :: xs) ++ j :: js := List.mem_append_right _ (List.mem_cons_self ..)
            exact between ha' hk' (hs _ hj).1 (hh.2.2 _ (List.mem_cons_self ..) _ (List.mem_cons_self ..))
              ((List.pairwise_cons.mp hh.2.1).1 _ hk)
      have hm (j : ι) : j ∈ a :: xs ↔ j ∈ C.val := by
        refine ⟨fun hj => (List.mem_cons.mp hj).elim (fun e => e ▸ ha') (hx _),fun hj => ?_⟩
        have hj' := ha.2 j hj
        rw [← List.cons_append,List.mem_append] at hj'
        exact hj'.resolve_right (fun h => hn j h hj)
      let p : Packet X S r := ⟨C,a::xs,(List.perm_ext_iff_of_nodup ht.1
        (Finset.nodup_toList _)).mpr (fun j => (hm j).trans Finset.mem_toList.symm),hh.1⟩
      have hr : Closed X S r zs := by
        intro i hi
        have hh' := hs i (List.mem_append_right _ hi)
        refine ⟨hh'.1,fun j hj => ?_⟩
        apply (List.mem_append.mp (hh'.2 j hj)).resolve_left
        intro hf
        have h₁ := (component_of C.property ((hm j).mp hf)).2
        have h₂ := component_eq (mem_component.mp hj).2
        exact hn _ hi (by rw [← h₁,← h₂];exact component_self X r hh'.1)
      obtain ⟨ps,hps⟩ := ih zs (by simp [WellFoundedRelation.rel,InvImage]) hh.2.1 ht.2.1 hr
      exact ⟨p::ps,by rw [List.flatMap_cons,hps];rfl⟩

end DSA.RAM.Grouping.AuxCatalogue
