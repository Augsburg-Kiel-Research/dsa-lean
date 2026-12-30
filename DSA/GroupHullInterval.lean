/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupHullLimits

@[expose] public section

namespace DSA.RAM.UnitHeap.Multi.Hull
open Exact Exact.Term Box
open scoped DSA.RAM.Block
variable {B a b n k j d i y x W z N : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {X : Instance ℕ} {l r : ℕ → ℕ}
   {ps : Fast.Located ℕ} {q : ℕ → ℕ}


variable {L R parent offset : ℕ → ℕ}

theorem any_job (f : ℕ → Prop) (hi : i < ps.length) :
    (∃ p ∈ stream ps, p.group = i ∧ f p.id) ↔ (∃ a ∈ ps[i].map Prod.fst, f a) := by
  constructor
  · rintro ⟨p,hp,rfl,hf⟩
    obtain ⟨_,hm⟩ := (in_stream p).mp hp
    exact ⟨_,List.mem_map_of_mem (f:=Prod.fst) hm,hf⟩
  · rintro ⟨a,ha,hf⟩
    obtain ⟨⟨b,y⟩,hb,rfl⟩ := List.mem_map.mp ha
    exact ⟨⟨b,i,y⟩,(in_stream _).mpr ⟨hi,hb⟩,rfl,hf⟩

theorem Catalog.representative (h : Catalog B W n X l r xs ps m) (hi : i < ps.length) :
    ∃ a ∈ ps[i].map Prod.fst, a < n := by
  have hh := h.nonempty _ (List.mem_map_of_mem (f:=List.map Prod.fst) (List.getElem_mem hi))
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ hh
  obtain ⟨p,hp,hg,-⟩ := (any_job (fun _ => True) hi).mpr ⟨a,ha,trivial⟩
  exact (any_job (fun a => a < n) hi).mp ⟨p,hp,hg,h.id_lt p hp⟩

theorem interval (h : Catalog B W n X l r xs ps m)
    (hl : Lower W ps l (stream ps).length L)
    (hr : Upper W ps r (stream ps).length R) (hi : i < ps.length) :
    L i < R i ∧ R i ≤ W ∧ ∀ t : ℚ, ((L i:ℚ) ≤ t ∧ t < (R i:ℚ)) ↔
      hull X t (ps[i].map Prod.fst) = true := by
  obtain ⟨a,ha,hna⟩ := h.representative hi
  have he (t : ℚ) : ((L i:ℚ) ≤ t ∧ t < (R i:ℚ)) ↔ hull X t (ps[i].map Prod.fst) = true := by
    rw [hl _ hi,hr _ hi,List.take_length,hull_iff]
    simp only [h.ranked.start,h.ranked.stop]
    rw [any_job (fun b => (l b:ℚ) ≤ t) hi,any_job (fun b => t < (r b:ℚ)) hi]
    have h₁ : (W:ℚ) ≤ t → ∃ j ∈ ps[i].map Prod.fst, (l j:ℚ) ≤ t :=
      fun ht => ⟨_,ha,le_trans (by exact_mod_cast (h.cap a hna).1.le) ht⟩
    have h₂ : t < 0 → ∃ j ∈ ps[i].map Prod.fst, t < (r j:ℚ) :=
      fun ht => ⟨_,ha,lt_of_lt_of_le ht (Nat.cast_nonneg _)⟩
    exact ⟨fun h => ⟨h.1.elim h₁ id,h.2.elim h₂ id⟩,fun h => ⟨.inr h.1,.inr h.2⟩⟩
  have hv := (he _).mpr (hull_contains X ha (X.active_start a))
  refine ⟨by exact_mod_cast (hv.1.trans_lt hv.2),?_,he⟩
  by_contra! hh
  have hu := (hr _ hi W).mp (by exact_mod_cast hh)
  rw [List.take_length] at hu
  rcases hu with hu|⟨p,hp,_,hu⟩
  · exact (not_lt.mpr (Nat.cast_nonneg _)) hu
  exact (not_lt.mpr (h.cap _ (h.id_lt _ hp)).2) (by exact_mod_cast hu)

/-- The endpoint functions are total. Only the initial segment is stored. -/
theorem intervals (h : Catalog B W n X l r xs ps m)
    (hl : Lower W ps l (stream ps).length L)
    (hr : Upper W ps r (stream ps).length R)
    (hp : Index ps Job.group parent) (ho : Index ps Job.row offset) :
    ∃ Y L' R', Hulls W X xs ps Y L' R' parent offset ∧
      fields ps.length L' = fields ps.length L ∧ fields ps.length R' = fields ps.length R := by
  let L' (i : ℕ) := if i < ps.length then L i else 0
  let R' (i : ℕ) := if i < ps.length then R i else 1
  have hv (i : ℕ) : L' i < R' i := by
    by_cases hi : i < ps.length
    · simpa [L',R',hi] using (interval h hl hr hi).1
    simp [L',R',hi]
  let Y : Instance ℕ := ⟨fun i => L' i,fun i => R' i,fun _ => 1,
    by intro i;exact_mod_cast hv i,fun _ => one_pos⟩
  refine ⟨Y,L',R',⟨⟨fun _ => rfl,fun _ => rfl⟩,?_,?_,?_,?_⟩,?_,?_⟩
  · intro j hj
    obtain ⟨ha,hb,_⟩ := interval h hl hr hj
    simpa [L',R',hj] using And.intro (ha.trans_le hb) hb
  · intro j hj s
    simpa [Y,Instance.Active,L',R',hj] using (interval h hl hr hj).2.2 s
  · intro a ha
    obtain ⟨p,hu,rfl⟩ := aligned h a ha
    rw [hp _ hu]
    exact ((in_stream _).mp hu).choose
  · intro a ha j hj hq
    obtain ⟨p,hu,rfl⟩ := aligned h a ha
    rw [hp _ hu] at hq
    subst j
    rw [ho _ hu]
    exact ((in_stream _).mp hu).choose_spec
  · exact List.map_congr_left (fun i hi => ite_eq_left (List.mem_range.mp hi))
  · exact List.map_congr_left (fun i hi => ite_eq_left (List.mem_range.mp hi))


end DSA.RAM.UnitHeap.Multi.Hull
