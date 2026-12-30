/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepUniform

@[expose] public section

/-!
# Numbering compressed objects

A block lists its members by their original identifiers and local
offsets. Numbering the blocks and looking up these identifiers produces
the sweep's object list and expansion data in the correct input order.
-/
namespace DSA.Machine.SweepTape

open DSA.Parameters.Trial
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev Block := Row × List Bound
abbrev blockCode := encProd rowCode (encList boundCode)
abbrev TinyInput := ℚ × List Boxing.Item
abbrev tinyCode := encProd encRat (encList Boxing.itemCode)
abbrev TinySolver := TinyInput → List Block

def membersOf (p : Block × ℕ) := p.1.2.map fun b => (b.1,p.2,b.2)
def chart (bs : List Block) := bs.zipIdx.flatMap membersOf

def collect (n : ℕ) (bs : List Block) : Packet :=
  (bs.map Prod.fst,(List.range n).map fun i => ((chart bs).lookup i).getD default)

def singleBlock (r : Boxing.Item) : Block := (r.1,[(r.2,0)])
def isTiny (t : ℚ) (r : Boxing.Item) := decide (r.1.2.2 ≤ t^40)

def assemble (g : TinySolver) (p : Data) : Packet :=
  let xs := p.2.zipIdx
  let bs := g (p.1,xs.filter (isTiny p.1))
  let rest := xs.filter fun r => !isTiny p.1 r
  collect p.2.length (bs ++ rest.map singleBlock)

theorem membersOf_time :
    ComputableInPolyTime membersOf (encProd blockCode encUnary)
      (encList (encProd encUnary boundCode)) := by
  unfold membersOf
  fun_prop

theorem chart_time : ComputableInPolyTime chart (encList blockCode)
    (encList (encProd encUnary boundCode)) := by
  unfold chart
  apply flatMapWithInput (zipIdx blockCode)
  exact membersOf_time.comp (snd _ _)

theorem collect_time : ComputableInPolyTime (fun p : ℕ × List Block => collect p.1 p.2)
    (encProd encUnary (encList blockCode)) packetCode := by
  unfold collect
  apply ComputableInPolyTime.prod
  · exact (ComputableInPolyTime.map (fst _ _)).comp (snd _ _)
  · apply mapWithInput (range.comp (fst _ _))
    exact (listLookup_with (chart_time.comp (fst _ _).snd') (snd _ _)).optionGetDWithInput
      (const default)

theorem isTiny_time : ComputableInPolyTime (fun p : ℚ × Boxing.Item => isTiny p.1 p.2)
    (encProd encRat Boxing.itemCode) encBool :=
  rat_le' (snd _ _).fst'.snd'.snd' (rat_pow' (fst _ _) (const 40))

theorem singleBlock_time : ComputableInPolyTime singleBlock Boxing.itemCode blockCode :=
  (fst _ _).prod (cons' ((snd _ _).prod (const 0)) (const []))

theorem assemble_time {g : TinySolver} (hg : ComputableInPolyTime g tinyCode (encList blockCode)) :
    ComputableInPolyTime (assemble g) dataCode packetCode := by
  have hx := (zipIdx rowCode).comp (snd encRat (encList rowCode))
  have hb := hg.comp ((fst _ _).prod (filterWith isTiny_time (fst _ _) hx))
  have hr := (ComputableInPolyTime.map singleBlock_time).comp
    (filterWith (bool_not.comp isTiny_time) (fst _ _) hx)
  have he := collect_time.comp (((length_list rowCode).comp (snd _ _)).prod (listAppend' hb hr))
  exact he.of_enc_eq fun _ => rfl

variable {ι γ : Type} {n : ℕ} {Y : Instance γ} {tag : ι ↪ ℕ}
    {host : ι → γ} {offset : ι → ℚ} {bs : List Block}

/-- The list may use any enumeration of the output labels. -/
structure Catalog (Y : Instance γ) (tag : ι ↪ ℕ) (host : ι → γ) (offset : ι → ℚ)
    (bs : List Block) where
  ids : List γ
  nodup : ids.Nodup
  all : ∀ b, b ∈ ids
  members : γ → List Bound
  assigned : ∀ b j u, (j,u) ∈ members b ↔ ∃ i, tag i = j ∧ host i = b ∧ offset i = u
  contents : bs = ids.map fun b => ((Y.start b,Y.stop b,Y.height b),members b)

def TinySpec (g : TinySolver) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (X : Instance ι) (tag : ι ↪ ℕ) (xs : List ι)
    (τ : ℚ), 0 < τ → τ ≤ 1/1000 → X.peak ≤ 1 → (∀ i, X.height i ≤ τ^40) →
    xs.Nodup → (∀ i, i ∈ xs) →
    ∃ (γ : Type) (_ : Fintype γ) (Y : Instance γ), ∃ host offset,
      Box.Compressed X τ Finset.univ Y ∧ Sweep.Expansion X Y (1+τ) host offset ∧
        Nonempty (Catalog Y tag host offset (g (τ,xs.map (Boxing.item X tag))))

theorem lookup_unique {β : Type} {xs : List (ℕ × β)} {j : ℕ} {b : β}
    (hm : (j,b) ∈ xs) (hu : ∀ v, (j,v) ∈ xs → v = b) : xs.lookup j = some b := by
  induction xs with
  | nil => simp at hm
  | cons p xs ih =>
    obtain ⟨k,u⟩ := p
    rw [List.lookup_cons]
    by_cases h : j = k
    · subst k
      simp [hu u List.mem_cons_self]
    · simp [beq_eq_false_iff_ne.mpr h]
      exact ih ((List.mem_cons.mp hm).resolve_left (fun e => h (congrArg Prod.fst e)))
        (fun v hv => hu _ (List.mem_cons_of_mem _ hv))

namespace Catalog

variable (C : Catalog Y tag host offset bs)

noncomputable def index : Fin C.ids.length ≃ γ :=
  Equiv.ofBijective C.ids.get ⟨List.nodup_iff_injective_get.mp C.nodup,
    fun j => List.mem_iff_get.mp (C.all j)⟩

theorem zip : bs.zipIdx = (List.finRange C.ids.length).map fun i =>
    (((Y.start (C.index i),Y.stop (C.index i),Y.height (C.index i)),
      C.members (C.index i)),i.val) := by
  have he := C.contents
  apply List.ext_getElem (by simp [he])
  intro i hi hj
  rw [List.getElem_zipIdx,List.getElem_map,List.getElem_finRange,Nat.zero_add]
  have hi' : i < bs.length := by simpa using hi
  congr 1
  apply Option.some.inj
  conv_lhs => rw [← List.getElem?_eq_getElem hi',he,List.getElem?_eq_getElem (by simpa using hj),
      List.getElem_map]
  rfl

theorem lookup (i : ι) :
    (chart bs).lookup (tag i) = some ((C.index.symm (host i)).val,offset i) := by
  rw [chart,C.zip]
  apply lookup_unique
  · exact List.mem_flatMap.mpr ⟨_,List.mem_map.mpr
      ⟨C.index.symm (host i),List.mem_finRange _,rfl⟩,
      List.mem_map.mpr ⟨(tag i,offset i),(C.assigned _ _ _).mpr
        ⟨i,rfl,(C.index.apply_symm_apply _).symm,rfl⟩,rfl⟩⟩
  · intro v hv
    obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp hv
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨⟨j,u⟩,hb,he⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨a,ha,hh,rfl⟩ := (C.assigned _ _ _).mp hb
    obtain rfl := tag.injective ha
    rw [hh,Equiv.symm_apply_apply]

noncomputable def projection {host : Fin n → γ} {offset : Fin n → ℚ}
    (C : Catalog Y Fin.valEmbedding host offset bs) : Projection n :=
  ⟨_,relabel Y C.index,C.index.symm ∘ host,offset⟩

theorem collect_eq {host : Fin n → γ} {offset : Fin n → ℚ}
    (C : Catalog Y Fin.valEmbedding host offset bs) :
    collect n bs = C.projection.packet := by
  rw [collect,Projection.packet,projection]
  congr 1
  · change bs.map Prod.fst = rows (relabel Y C.index)
    rw [rows_eq]
    calc
      _ = C.ids.map (fun b => (Y.start b,Y.stop b,Y.height b)) := by
        conv_lhs => rw [C.contents,List.map_map]
        rfl
      _ = _ := by
        have h := congrArg (List.map fun b => (Y.start b,Y.stop b,Y.height b))
          (List.map_get_finRange C.ids)
        rw [List.map_map] at h
        exact h.symm
  · rw [range_eq,List.map_map,List.ofFn_eq_map]
    exact List.map_congr_left (fun i _ => congrArg (fun o => Option.getD o default) (C.lookup i))

end Catalog
end DSA.Machine.SweepTape
