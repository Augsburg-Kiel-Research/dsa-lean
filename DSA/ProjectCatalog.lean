/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectHigh
public import DSA.ReductionTapeProjection
public import DSA.SweepTinySolver

@[expose] public section

namespace DSA.Project
open Finset Box Box.Ordinary Machine Machine.SweepTape

/-! The projection machine uses the existing compressor and catalog.
The split into tiny records and singletons is made from the input
alone. The packing, exceptions and partition are never read. -/

variable {ι γ : Type} [Fintype ι] {X : Instance ι} {p : Params} {Y : Instance γ}

variable (l : Box.Layout X p.τ (tiny X p) Y)

def host (i : ι) : Objects X p γ :=
  if h : X.height i ≤ p.h then .inr (l.host ⟨i,mem_tiny.mpr h⟩)
  else .inl ⟨i,mem_rest.mpr (not_le.mp h)⟩

def offset (i : ι) : ℚ :=
  if h : X.height i ≤ p.h then l.offset ⟨i,mem_tiny.mpr h⟩ else 0

theorem expansion :
    Sweep.Expansion X (objects X p Y) (1+p.τ) (host l) (offset l) := by
  have ht := p.τp
  refine ⟨by positivity,?_,?_,?_⟩
  · intro i t ha
    unfold host
    split
    · exact l.lifetime _ t ha
    · exact ha
  · intro i
    unfold host offset
    split
    · exact l.within _
    · change 0 ≤ (0:ℚ) ∧ 0 + X.height i ≤ (1+p.τ) * X.height i
      rw [zero_add]
      exact ⟨le_rfl,le_mul_of_one_le_left (X.pos i).le (by linarith)⟩
  · intro i j hn hm he
    unfold host at he
    unfold offset
    split_ifs at he ⊢ <;> simp only [Sum.inl.injEq,Sum.inr.injEq] at he
    · exact l.sep _ _ (fun h => hn (congrArg Subtype.val h)) hm he
    · exact (hn (congrArg Subtype.val he)).elim

variable {n : ℕ}

theorem tiny_filter (X : Instance (Fin n)) (p : Params) :
    (Machine.rows X).zipIdx.filter (isTiny p.τ) =
      (ordered (tiny X p)).map (Boxing.item (restrictTo X (tiny X p)) (subtag (tiny X p))) := by
  apply ordered_filter
  intro i
  simp [isTiny,Boxing.item,mem_tiny,Params.h]

theorem rest_filter (X : Instance (Fin n)) (p : Params) :
    ((Machine.rows X).zipIdx.filter fun r => !isTiny p.τ r) =
      (ordered (rest X p)).map (Boxing.item (restrictTo X (rest X p)) (subtag (rest X p))) := by
  apply ordered_filter
  intro i
  simp [isTiny,Boxing.item,mem_rest,Params.h]

variable {X : Instance (Fin n)} {bs : List Block}

def singletons (X : Instance (Fin n)) (p : Params) :=
  ((Machine.rows X).zipIdx.filter fun r => !isTiny p.τ r).map singleBlock

def nominalCatalog (l : Box.Layout X p.τ (tiny X p) Y)
    (C : Catalog Y (subtag (tiny X p)) l.host l.offset bs) :
    Catalog (objects X p Y) Fin.valEmbedding (host l) (offset l) (bs ++ singletons X p) where
  ids := C.ids.map .inr ++ (ordered (rest X p)).map .inl
  nodup := List.nodup_append.mpr ⟨C.nodup.map Sum.inr_injective,
    (ordered_nodup _).map Sum.inl_injective,by simp⟩
  all := by
    rintro (i|b)
    · exact List.mem_append_right _ (List.mem_map_of_mem (ordered_all _ i))
    · exact List.mem_append_left _ (List.mem_map_of_mem (C.all b))
  members := Sum.elim (fun i => [(i.val.val,0)]) C.members
  assigned := by
    rintro (i|b) j z
    · change (j,z) ∈ [(i.val.val,(0:ℚ))] ↔ _
      constructor
      · intro hm
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hm)
        have hi := (mem_rest.mp i.property).not_ge
        exact ⟨i,rfl,by simp [host,hi],by simp [offset,hi]⟩
      · rintro ⟨k,rfl,hb,rfl⟩
        by_cases hk : X.height k ≤ p.h
        · simp [host,hk] at hb
        obtain rfl : (⟨k,mem_rest.mpr (not_le.mp hk)⟩ : ↥(rest X p)) = i := by
          simpa [host,hk] using hb
        simp [offset,hk]
    · change (j,z) ∈ C.members b ↔ _
      rw [C.assigned]
      constructor
      · rintro ⟨i,rfl,rfl,rfl⟩
        have hi := mem_tiny.mp i.property
        exact ⟨i,rfl,by simp [host,hi],by simp [offset,hi]⟩
      · rintro ⟨i,rfl,hb,rfl⟩
        by_cases hi : X.height i ≤ p.h
        · exact ⟨⟨i,mem_tiny.mpr hi⟩,rfl,by simpa [host,hi] using hb,by simp [offset,hi]⟩
        · simp [host,hi] at hb
  contents := by
    rw [singletons,rest_filter,List.map_append,List.map_map,List.map_map,List.map_map]
    congr 1
    exact C.contents

structure PacketSpec (X : Instance (Fin n)) (p : Params) (P : Projection n) : Prop where
  minimum : ∀ i, p.h ≤ P.Z.height i
  peak : P.Z.peak ≤ 2
  expansion : Sweep.Expansion X P.Z (1+p.τ) P.owner P.offset
  comparison : ∀ {y H}, X.Fits y H → Partition X p y →
    P.Z.Feasible (((p.nominal*(1+p.b):ℚ):ℝ)*H)

theorem assemble_spec (p : Params) (hp : X.peak = 1) :
    ∃ P : Projection n, assemble Tiny.solve (p.τ,Machine.rows X) = P.packet ∧
      PacketSpec X p P := by
  let J := tiny X p
  let Z := restrictTo X J
  have hs : ∀ i, Z.height i ≤ p.τ^40 := fun i => (mem_tiny (X := X) (p := p) (i := i.val)).mp (show i.val ∈ tiny X p from i.property)
  obtain ⟨β,hβ,W,f,u,hc,he,⟨C⟩⟩ := Tiny.solve_spec Z (subtag J) (ordered J) p.τ
    p.τp p.τsmall ((Reduction.restricted_peak X J).trans hp.le) hs
    (ordered_nodup _) (ordered_all _)
  let l := Reduction.liftLayout he
  let E := (nominalCatalog l C).index
  have h := Reduction.liftCompressed hc he
  refine ⟨(nominalCatalog l C).projection,?_,fun i => minimum h (E i),
    (Reduction.relabel_peak _ E).trans (peak_two h hp.le),Parameters.Trial.expansion_relabel (expansion l) E,?_⟩
  · simp only [SweepTape.assemble,show (Machine.rows X).length = n by simp [Machine.rows],
      tiny_filter]
    exact (nominalCatalog l C).collect_eq
  intro y H hy P
  classical
  obtain ⟨v,hv⟩ := comparison h hp hy P
  exact ⟨v ∘ E,Reduction.relabel_fits E hv⟩

end DSA.Project
