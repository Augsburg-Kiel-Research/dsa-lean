/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachineLabels

@[expose] public section

/-!
# Polynomial-time assembly of the auxiliary boxes

Each component becomes one half-open interval of height τ¹⁸.
Its internal packing is the output of the small-request machine at
slack τ and load cap τ¹⁸. The resulting block list retains the input
identifiers and offsets needed by the sweep.
-/

namespace DSA.Machine.Boxing.Aux
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box DSA.Box.Auxiliary DSA.Machine.SweepTape

def makeBlock (p : ℚ × List Item) : Block :=
  ((Layers.lo p.2,Layers.hi p.2,p.1^18),Layers.solve ((p.1,p.1^18),p.2))

def blocks (p : ℚ × List Boxing.Entry) := (allGroups p.2).map fun g => makeBlock (p.1,g)

theorem makeBlock_time : ComputableInPolyTime makeBlock tinyCode blockCode := by
  have ht := fst encRat (encList itemCode)
  have hc := rat_pow' ht (const 18)
  have hg := snd encRat (encList itemCode)
  exact ((Layers.lo_time.comp hg).prod ((Layers.hi_time.comp hg).prod hc)).prod
    (Layers.solve_time.comp ((ht.prod hc).prod hg))

theorem blocks_time : ComputableInPolyTime blocks
    (encProd encRat (encList Boxing.entryCode)) (encList blockCode) :=
  mapWith makeBlock_time (fst _ _) (allGroups_time.comp (snd _ _))

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {r : ι → ℕ} {n : ℚ → ℕ}
    {rs : List ι} {τ : ℚ}

def subtag (tag : ι ↪ ℕ) (S : Finset ι) : ↥S ↪ ℕ :=
  ⟨fun i => tag i.val,fun _ _ h => Subtype.ext (tag.injective h)⟩

def localY (τ : ℚ) (C : Label X rs.toFinset r) :=
  Algorithm.pack X τ (τ^18) (ordered rs C.val)

noncomputable def offset (X : Instance ι) (r : ι → ℕ) (τ : ℚ) (rs : List ι)
    (i : ↥rs.toFinset) := localY τ (host X rs.toFinset r i) i

def members (tag : ι ↪ ℕ) (τ : ℚ) (C : Label X rs.toFinset r) :=
  (ordered rs C.val).map fun j => (tag j,localY τ C j)

theorem assigned (tag : ι ↪ ℕ) (τ : ℚ) (C : Label X rs.toFinset r) (j : ℕ) (u : ℚ) :
    (j,u) ∈ members tag τ C ↔ ∃ i : ↥rs.toFinset, tag i = j ∧
      host X rs.toFinset r i = C ∧ offset X r τ rs i = u := by
  constructor
  · intro hm
    obtain ⟨k,hk,he⟩ := List.mem_map.mp hm
    have hc := (mem_ordered C).mp hk
    let i : ↥rs.toFinset := ⟨k,(component_of C.property hc).1⟩
    have hh := (host_eq i C).mpr hc
    refine ⟨i,congrArg Prod.fst he,hh,?_⟩
    rw [offset,hh]
    exact congrArg Prod.snd he
  · rintro ⟨i,rfl,rfl,rfl⟩
    exact List.mem_map.mpr ⟨i,(mem_ordered _).mpr (component_self X r i.property),rfl⟩

theorem makeBlock_eq (tag : ι ↪ ℕ) (ht : 0 < τ) (h1 : τ ≤ 1/1000)
    (hh : ∀ i, X.height i ≤ τ^40) (hr : rs.Nodup) (C : Label X rs.toFinset r) :
    let Y := intervals X rs.toFinset r ht
    makeBlock (τ,records tag C) = ((Y.start C,Y.stop C,Y.height C),members tag τ C) := by
  have he := records_ends tag C ht
  have ha := Layers.solve_eq X tag ht (by linarith) (hr.filter (fun j => decide (j ∈ C.val)))
    (C := τ^18) (fun i _ => (hh i).trans (auxiliary_small ht h1))
  apply Prod.ext
  · have hlo := congrArg Prod.fst he
    have hhi := congrArg Prod.snd he
    exact Prod.ext hlo (Prod.ext hhi rfl)
  · exact ha

theorem local_inside (h : Root X τ rs.toFinset r n) (ht : 0 < τ) (h1 : τ ≤ 1/1000)
    (hh : ∀ i, X.height i ≤ τ^40) (hr : rs.Nodup) (C : Label X rs.toFinset r) :
    Inside X ((1+τ)*τ^18) (ordered rs C.val) (localY τ C) := by
  apply Algorithm.pack_spec ht (by linarith) (by positivity)
  · intro t
    rw [amount,((ordered_perm C hr).map _).sum_eq]
    exact individual_load h C t
  · exact fun i _ => (hh i).trans (auxiliary_small ht h1)

theorem blocks_spec (tag : ι ↪ ℕ) (h : Root X τ rs.toFinset r n) (ht : 0 < τ)
    (h1 : τ ≤ 1/1000) (hh : ∀ i, X.height i ≤ τ^40) (hr : rs.Nodup) :
    let S := rs.toFinset
    let Y := intervals X S r ht
    let Z := Box.Ordinary.restrictTo X S
    ∃ host offset, Sweep.Expansion Z Y (1+τ) host offset ∧
      Nonempty (Catalog Y (subtag tag S) host offset (blocks (τ,Tiny.entries X tag rs r))) := by
  let f := host X rs.toFinset r
  have hm (i : ↥rs.toFinset) : i.val ∈ ordered rs (f i).val :=
    (mem_ordered _).mpr (component_self X r i.property)
  have hy := local_inside h ht h1 hh hr
  refine ⟨f,offset X r τ rs,⟨by positivity,?_,?_,?_⟩,
    ⟨⟨names X rs r,List.nodup_dedup _,names_all,members tag τ,assigned tag τ,?_⟩⟩⟩
  · intro i t ha
    exact (active_iff _ _ _).mpr ⟨i,component_self X r i.property,ha⟩
  · intro i
    exact ⟨(hy _).bottom i (hm i),(hy _).top i (hm i)⟩
  · intro i j hne hmeet he
    change f i = f j at he
    simp only [offset]
    rw [show host X rs.toFinset r i = f j from he]
    exact (hy (f j)).sep i (he ▸ hm i) j (hm j) (fun he' => hne (Subtype.ext he')) hmeet
  · simp only [blocks,allGroups_eq,List.map_map]
    exact List.map_congr_left (fun C _ => makeBlock_eq tag ht h1 hh hr C)

end DSA.Machine.Boxing.Aux
