/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallResult
public import DSA.SmallCollect

@[expose] public section

/-!
# Merging encoded classes at common height
-/
namespace DSA.Machine.Boxing.Fine
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box.Fine (Ledger)
open DSA.Box
open Algorithm (Trays Good join sing level depth level_le blank)
open Layers (Cells labels labels_time tag_exists labels_eq encode State Digits value valueFrom value_cons
  chosen record record_time select_eq owner_eq hue hue_eq hue_le container container_spec unique_group
  chosen_spec flatten_eq mem_eq Model stateCode)
open Layers (Result resultCode Problem problem Agrees merge merge_time)

open Box.Fine (collect part)

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {tag : ι ↪ ℕ}
    {u : ℚ} {i : ι} {xs : List ι}

theorem merge_spec {ks : List ℕ} {key : ι → ℕ} {f : ℕ → Trays ι} {g : ℕ → Result}
    (hn : ks.Nodup) (hd : xs.Nodup) (htags : ∀ i ∈ xs, key i ∈ ks)
    (hf : ∀ k ∈ ks, Agrees X tag u i (part xs key k) (f k) (g k)) :
    Agrees X tag u i xs (collect ks f) (merge (ks.map g)) := by
  induction ks generalizing xs with
  | nil =>
    have he : xs = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun i hi => by simpa using htags i hi
    rw [he]
    refine ⟨by constructor <;> simp [collect,blank],rfl,?_,?_⟩
    · simp [collect,blank]
    · exact fun _ => rfl
  | cons k ks ih =>
    obtain ⟨hk,hn⟩ := List.nodup_cons.mp hn
    let pred := fun i => decide (key i = k)
    let rest := xs.filter fun i => !pred i
    have hp : (part xs key k ++ rest).Perm xs := List.filter_append_perm pred xs
    have htags' (j : ι) (hj : j ∈ rest) : key j ∈ ks := by
      obtain ⟨hj,hne⟩ := List.mem_filter.mp hj
      exact (List.mem_cons.mp (htags j hj)).resolve_left (by simpa [pred] using hne)
    have hpart (j : ℕ) (hj : j ∈ ks) : part rest key j = part xs key j := by
      unfold part rest
      rw [List.filter_filter]
      apply List.filter_congr
      intro i _
      have hne : j ≠ k := fun he => hk (he ▸ hj)
      by_cases he : key i = j <;> simp [pred,he,hne]
    have hr := ih hn (hd.filter _) htags' (fun j hj => by
      rw [hpart j hj]
      exact hf j (List.mem_cons_of_mem k hj))
    have hl := hf k (List.mem_cons_self ..)
    exact hl.join hr hp hd

end DSA.Machine.Boxing.Fine
