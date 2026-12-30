/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinFlags

@[expose] public section

/-!
# Subdivision preserves the parity identity

Extend an existing flag by a maximal chain in a smaller face. Interior
deletions cancel in pairs. Only deletions at the boundary survive.
-/

namespace DSA.Join.Tucker
open Finset

noncomputable def subdiv (p : Cochain Face) (S : Face) (T : Flags) : Bit :=
  if _h : S.Nonempty then
    ∑ x ∈ S.attach, subdiv p (S.erase x.val) (insert S T)
  else p T
termination_by S.card
decreasing_by exact card_erase_lt_of_mem x.property

@[simp] theorem subdiv_nil (p : Cochain Face) (T : Flags) : subdiv p ∅ T = p T := by
  rw [subdiv]
  simp

variable {n m : ℕ} {S : Face} {T : Flags} {f : Face → Vertex}

theorem subdiv_step (p : Cochain Face) (hs : S.Nonempty) (T : Flags) :
    subdiv p S T = ∑ x ∈ S, subdiv p (S.erase x) (insert S T) := by
  rw [subdiv,dite_eq_left hs]
  simp only [sum_attach _ (fun x => subdiv p (S.erase x) (insert S T))]

structure Fit (n : ℕ) (S : Face) (T : Flags) : Prop where
  valid : Valid S
  within : Within S n
  nested : Chain n T
  below : ∀ U ∈ T, S ⊂ U

theorem Fit.fresh (h : Fit n S T) : S ∉ T :=
  fun hs => (h.below _ hs).2 (Subset.refl _)

theorem Fit.next (h : Fit n S T) {x : Vertex} (hx : x ∈ S) :
    Fit n (S.erase x) (insert S T) := by
  have he := erase_ssubset hx
  refine ⟨h.valid.subset he.1,h.within.subset he.1,
    h.nested.insert ⟨h.valid,h.within,⟨x,hx⟩⟩ (fun U hu => (h.below U hu).1),?_⟩
  intro U hu
  rcases mem_insert.mp hu with rfl|hu
  · exact he
  · exact he.trans (h.below _ hu)

theorem Fit.empty (hs : Legal n S) : Fit n S ∅ :=
  ⟨hs.valid,hs.within,⟨by simp,by simp⟩,by simp⟩

namespace Labeling
variable (h : Labeling n m f)
include h

theorem large (hs : Fit n S T) (hk : m < S.card+T.card) : subdiv (pull phi f) S T = 0 := by
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · rw [subdiv_step _ hn]
      apply sum_eq_zero
      intro x hx
      apply ih _ (erase_ssubset hx) (hs.next hx)
      rw [card_insert_of_notMem hs.fresh]
      have he := card_erase_add_one hx
      omega
    · rw [not_nonempty_iff_eq_empty.mp hn] at hs hk ⊢
      simp only [card_empty,zero_add] at hk
      rw [subdiv_nil]
      exact h.pull_large hs.nested hk

theorem relation (hs : Fit n S T) (hn : S.Nonempty ∨ T.Nonempty) :
    let p := pull phi f
    subdiv p S T + subdiv p (rev S) (T.image rev) =
      delta (fun U => subdiv p U T) S + delta (subdiv p S) T := by
  let p := pull phi f
  change subdiv p S T + subdiv p (rev S) (T.image rev) =
    delta (fun U => subdiv p U T) S + delta (subdiv p S) T
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    by_cases hl : S.Nonempty
    · rw [subdiv_step p hl T,subdiv_step p (rev_nonempty hl),rev,sum_image opp_inj.injOn,
        ← sum_add_distrib]
      have he (x : Vertex) (hx : x ∈ S) :
          subdiv p (S.erase x) (insert S T) +
            subdiv p ((S.image opp).erase (opp x)) (insert (S.image opp) (T.image rev)) =
          delta (fun U => subdiv p U (insert S T)) (S.erase x) +
            (subdiv p (S.erase x) T + delta (fun U => subdiv p (S.erase x) (insert S U)) T) := by
        rw [← delta_insert _ hs.fresh]
        have hr := ih _ (erase_ssubset hx) (hs.next hx) (Or.inr (insert_nonempty _ _))
        rw [rev_erase,image_insert] at hr
        exact hr
      rw [sum_congr rfl he,sum_add_distrib,
        show (∑ x ∈ S, delta (fun U => subdiv p U (insert S T)) (S.erase x)) = 0 from
          square_zero (fun U => subdiv p U (insert S T)) S,
        zero_add,sum_add_distrib]
      congr 1
      unfold delta
      rw [sum_comm]
      apply sum_congr rfl
      intro U _
      exact (subdiv_step p hl _).symm
    · have ht := hn.resolve_left hl
      rw [not_nonempty_iff_eq_empty.mp hl] at hs ⊢
      simpa only [rev,image_empty,subdiv_nil,delta,sum_empty,zero_add] using
        h.pull_relation hs.nested ht

end Labeling
end DSA.Join.Tucker
