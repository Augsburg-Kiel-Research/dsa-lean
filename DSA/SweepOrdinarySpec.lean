/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepOrdinaryStack

@[expose] public section

/-!
# Correctness of the ordinary box catalogue
-/
namespace DSA.Machine.Tiny.Stacking

open DSA.Box DSA.Box.Ordinary Finset
open DSA.Machine.SweepTape (TinyInput Block Catalog)

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {τ : ℚ} {J S : Finset ι}
    {G : Finset (Finset ι)} {gs : List (List ι)} {xs ys : List ι}

def raw (X : Instance ι) (tag : ι ↪ ℕ) (τ : ℚ) (xs : List ι) (A : Finset ι) : TinyInput :=
  (τ,(xs.filter fun i => decide (i ∈ A)).map (Boxing.item X tag))

def records (X : Instance ι) (tag : ι ↪ ℕ) (τ : ℚ) (xs : List ι)
    (P : Plan X τ J S G) (b : P.Label) :=
  members (raw X tag τ xs b.1.val) b.2.val

variable (tag : ι ↪ ℕ)

theorem number_eq (hn : ys.Nodup) (i : ι) :
    number (τ,ys.map (Boxing.item X tag)) (Boxing.item X tag i) =
      index X tag ys.toFinset (τ^18) i := by
  simp only [number,weight_eq _ _ _ hn]
  rfl

theorem position_eq (hn : ys.Nodup) (i : ι) :
    position (τ,ys.map (Boxing.item X tag)) (Boxing.item X tag i) =
      (tag i,bottom X tag ys.toFinset (τ^18) i) := by
  simp only [position,weight_eq _ _ _ hn,number_eq tag hn]
  rfl

theorem records_spec (hf : Family X τ J S G) (ht : 0 < τ) (hh : ∀ i, X.height i ≤ τ^40)
    (hn : xs.Nodup) (hx : ∀ i,i ∈ xs) :
    let P := layout tag hf ht hh
    ∀ b j u, (j,u) ∈ records X tag τ xs P b ↔
      ∃ i : ↥(J \ S), subtag tag (J \ S) i = j ∧ P.assigned i = b ∧ P.offset (P.owner i) i = u := by
  intro P b j u
  let ys := xs.filter fun i => decide (i ∈ b.1.val)
  have he : ys.toFinset = b.1.val := by ext i; simp [ys,hx]
  have hnum (i : ι) : number (τ,ys.map (Boxing.item X tag)) (Boxing.item X tag i) =
      P.box b.1 i := by rw [number_eq tag (hn.filter _),he]; rfl
  have hpos (i : ι) : position (τ,ys.map (Boxing.item X tag)) (Boxing.item X tag i) =
      (tag i,P.offset b.1 i) := by rw [position_eq tag (hn.filter _),he]; rfl
  change (j,u) ∈ members (τ,ys.map (Boxing.item X tag)) _ ↔ _
  rw [members,List.filter_map,List.map_map,List.mem_map]
  simp only [Function.comp_apply,hnum,hpos,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨i,⟨hi,hb⟩,e⟩
    have hc : i ∈ b.1.val := he ▸ List.mem_toFinset.mpr hi
    let a : ↥(J \ S) := ⟨i,hf.mem b.1.property hc⟩
    refine ⟨a,congrArg Prod.fst e,(assigned_iff P a b).mpr ⟨hc,hb⟩,?_⟩
    rw [(P.owner_eq a b.1).mpr hc]
    exact congrArg Prod.snd e
  · rintro ⟨i,rfl,hi,rfl⟩
    obtain ⟨hc,hb⟩ := (assigned_iff P i b).mp hi
    refine ⟨i,⟨List.mem_toFinset.mp (he.symm ▸ hc),hb⟩,?_⟩
    rw [(P.owner_eq i b.1).mpr hc]
    rfl

theorem block_eq (hf : Family X τ J S G) (ht : 0 < τ) (hh : ∀ i, X.height i ≤ τ^40)
    (hn : xs.Nodup) (hs : ys.Sublist xs)
    (b : (layout tag hf ht hh).Label) (hy : ys.toFinset = b.1.val) :
    let P := layout tag hf ht hh
    let Y := P.boxes ht
    block (τ,ys.map (Boxing.item X tag)) b.2.val =
      ((Y.start b,Y.stop b,Y.height b),records X tag τ xs P b) := by
  intro P Y
  have hn' : ys ≠ [] := by
    obtain ⟨i,hi⟩ := hf.nonempty _ b.1.property
    exact List.ne_nil_of_mem (List.mem_toFinset.mp (hy.symm ▸ hi))
  have he := (Boxing.Layers.endpoints X tag ys).trans (hull_eq hn')
  rw [hy] at he
  have hlo := congrArg Prod.fst he
  have hhi := congrArg Prod.snd he
  refine Prod.ext (Prod.ext hlo (Prod.ext hhi rfl)) ?_
  simp only [records,raw,← hy,canonical hs hn]
  rfl

omit [DecidableEq ι] in
theorem mem_blocks (v : Block) :
    v ∈ blocks (τ,gs.map (List.map (Boxing.item X tag))) ↔
      ∃ s ∈ gs, ∃ i ∈ s, block (τ,s.map (Boxing.item X tag))
        (number (τ,s.map (Boxing.item X tag)) (Boxing.item X tag i)) = v := by
  simp only [blocks,List.mem_dedup,List.flatMap_map,Function.comp_apply,List.mem_flatMap,output,List.map_map,List.mem_map]

theorem blocks_eq (hf : Family X τ J S (labels gs)) (ht : 0 < τ) (hh : ∀ i, X.height i ≤ τ^40)
    (hn : xs.Nodup) (hg : ∀ s ∈ gs,s.Sublist xs) (v : Block) :
    let P := layout tag hf ht hh
    let Y := P.boxes ht
    v ∈ blocks (τ,gs.map (List.map (Boxing.item X tag))) ↔
      ∃ b, ((Y.start b,Y.stop b,Y.height b),records X tag τ xs P b) = v := by
  intro P Y
  rw [mem_blocks]
  constructor
  · rintro ⟨s,hs,i,hi,rfl⟩
    let C : ↥(labels gs) := ⟨s.toFinset,mem_image_of_mem _ (List.mem_toFinset.mpr hs)⟩
    let b : P.Label := ⟨C,⟨P.box C i,mem_image_of_mem _ (List.mem_toFinset.mpr hi)⟩⟩
    rw [number_eq tag ((hg _ hs).nodup hn)]
    exact ⟨b,(block_eq tag hf ht hh hn (hg _ hs) b rfl).symm⟩
  · rintro ⟨b,rfl⟩
    obtain ⟨s,hs,he⟩ := mem_image.mp b.1.property
    obtain ⟨i,hi,hb⟩ := mem_image.mp b.2.property
    have hs' := List.mem_toFinset.mp hs
    refine ⟨s,hs',i,List.mem_toFinset.mp (he.symm ▸ hi),?_⟩
    have he' : number (τ,s.map (Boxing.item X tag)) (Boxing.item X tag i) = b.2.val := by
      rw [number_eq tag ((hg _ hs').nodup hn),he]
      exact hb
    rw [he']
    exact block_eq tag hf ht hh hn (hg _ hs') b he

theorem blocks_spec (hf : Family X τ J S (labels gs)) (ht : 0 < τ) (h1 : τ ≤ 1)
    (hh : ∀ i, X.height i ≤ τ^40)
    (hn : xs.Nodup) (hx : ∀ i,i ∈ xs) (hg : ∀ s ∈ gs,s.Sublist xs) :
    let P := layout tag hf ht hh
    let Y := P.boxes ht
    ∃ host offset, Sweep.Expansion (restrictTo X (J \ S)) Y (1+τ) host offset ∧
      Nonempty (Catalog Y (subtag tag (J \ S)) host offset
        (blocks (τ,gs.map (List.map (Boxing.item X tag))))) := by
  intro P Y
  obtain ⟨hw,hs⟩ := P.internal ht h1
  refine ⟨P.assigned,(fun i => P.offset (P.owner i) i),⟨by positivity,P.lifetime ht,hw,
    fun i j hn _ => hs i j hn⟩,?_⟩
  exact catalog (records X tag τ xs P) (assigned_surjective P)
    (records_spec tag hf ht hh hn hx) (blocks_eq tag hf ht hh hn hg) (List.nodup_dedup _)

end DSA.Machine.Tiny.Stacking
