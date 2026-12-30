/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMOrdinaryData

@[expose] public section

namespace DSA.RAM.Grouping.Catalogue
open Exact Exact.Term
open scoped DSA.RAM.Block

open DSA.Box DSA.Box.Ordinary DSA.Machine.Tiny Finset

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {τ : ℚ}
    {J S : Finset ι} {xs : List ι} {gs : List (List ι)}
    {P : Plan X τ J S (labels gs)} {tag : ι ↪ ℕ}
    {B s w h n i k : ℕ} {m t : Mem}

variable [Fintype ι] (d : Setup X tag τ gs s w h n B) (hf : Family X τ J S (labels gs))



theorem weight_eq (P : Plan X τ J S (labels gs)) (i : ↥(J \ S)) :
    (instanceData d P).weight i =
      rank X tag (P.owner i).val (fun _ => 0) i.val := by
  let p := fun j => decide (number P j = number P i.val ∧ tag j < tag i.val)
  have he : (instanceData d P).weight i = ((gs.flatten.filter p).map X.height).sum := by
    rw [← listing_map P,List.filter_map,List.map_map]
    rfl
  rw [he,← List.sum_toFinset _ (d.nodup.filter _),rank]
  congr 1
  ext j
  simp only [p,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,mem_filter,DSA.Machine.Tiny.before,
    lt_self_iff_false,decide_false,decide_true,Bool.true_and,Bool.false_or]
  rw [number_owner,← selected_eq P (P.owner i),selected]
  simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_assoc]

theorem index_eq (i : ↥(J \ S)) :
    (instanceData d (plan d hf)).index i = (plan d hf).box ((plan d hf).owner i) i.val := by
  rw [Data.index,weight_eq]
  rfl

theorem offset_eq (i : ↥(J \ S)) :
    (instanceData d (plan d hf)).offset i =
      (plan d hf).offset ((plan d hf).owner i) i.val := by
  rw [Data.offset,weight_eq,index_eq]
  rfl

def pairKey (P : Plan X τ J S (labels gs)) (b : P.Label) : Key :=
  (ordinal gs b.1,b.2.val)

omit [Fintype ι] in
theorem pairKey_inj (P : Plan X τ J S (labels gs)) : Function.Injective (pairKey P) := by
  rintro ⟨C,j⟩ ⟨D,k⟩ he
  have hh : C = D := ordinal_inj gs (congrArg Prod.fst he)
  subst D
  exact congrArg (Sigma.mk C) (Subtype.ext (congrArg Prod.snd he) : j = k)

theorem key_eq (i : ↥(J \ S)) :
    (instanceData d (plan d hf)).key i = pairKey (plan d hf) ((plan d hf).assigned i) :=
  Prod.ext (number_owner _ _) (index_eq d hf i)

theorem keys_iff {bs : List Key} (hc : Compiled (instanceData d (plan d hf)) t bs) (k : Key) :
    k ∈ bs ↔ ∃ b, pairKey (plan d hf) b = k := by
  rw [hc.keys]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact ⟨_,(key_eq d hf i).symm⟩
  · rintro ⟨b,rfl⟩
    obtain ⟨i,rfl⟩ := Stacking.assigned_surjective (plan d hf) b
    exact ⟨i,listing_mem (plan d hf) i,key_eq d hf i⟩

theorem dense {bs : List Key} (hc : Compiled (instanceData d (plan d hf)) t bs) :
    ∃ e : (plan d hf).Label ≃ Fin bs.length, ∀ b, bs.get (e b) = pairKey (plan d hf) b := by
  let P := plan d hf
  let f (b : P.Label) : Fin bs.length :=
    ⟨bs.idxOf (pairKey P b),List.idxOf_lt_length_iff.mpr ((keys_iff d hf hc _).mpr ⟨b,rfl⟩)⟩
  have he (b) : bs.get (f b) = pairKey P b := List.idxOf_get _
  have hin : Function.Injective f := by
    intro b c hh
    apply pairKey_inj P
    rw [← he b,← he c,hh]
  have hsur : Function.Surjective f := by
    intro j
    obtain ⟨b,hb⟩ := (keys_iff d hf hc _).mp (List.get_mem bs j)
    exact ⟨b,(List.nodup_iff_injective_get.mp hc.nodup) ((he b).trans hb)⟩
  exact ⟨Equiv.ofBijective f ⟨hin,hsur⟩,he⟩

end DSA.RAM.Grouping.Catalogue
