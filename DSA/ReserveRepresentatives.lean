/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveTestAgreement

/-!
# Representatives for all reserve tests of a copy

For each partition code use its first slot. A marked code determines
one unit. On the other codes all rows stop, and the cutoffs agree
between a slot and its representative off an exceptional set of small
total width. Both the representatives and the bound are independent
of the choices of random indices.
-/

@[expose] public section

namespace DSA.Reserve.Variation.Partition

open Finset

def firstIndex (P : Partition) (c : ℤ ⊕ ℕ) :=
  let slots := (range (P.n+1)).filter fun i => P.code i = c
  if h : slots.Nonempty then slots.min' h else 0

theorem first_index_spec (P : Partition) {l : ℕ} (hl : l ≤ P.n) :
    P.firstIndex (P.code l) ≤ l ∧ P.code (P.firstIndex (P.code l)) = P.code l := by
  let slots := (range (P.n+1)).filter fun i => P.code i = P.code l
  have hm : l ∈ slots := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hl),rfl⟩
  have h : slots.Nonempty := ⟨l,hm⟩
  unfold firstIndex
  dsimp only
  rw [dite_eq_left h]
  exact ⟨min'_le _ _ hm,(mem_filter.mp (min'_mem slots h)).2⟩

theorem same_marked {P : Partition} {k l : ℕ}
    (hm : P.coord k ∈ P.marked) (he : P.code k = P.code l) : P.coord k = P.coord l := by
  unfold code at he
  rw [ite_eq_left hm] at he
  split at he
  · exact Sum.inl.inj he
  · contradiction

end DSA.Reserve.Variation.Partition

namespace DSA.Parameters.Trial

open Finset Reserve Time Reserve.Variation

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H) (y : ι → ℚ) {d : ℕ} {V : Node ι}

/-- One representative per piece suffices for the threshold assignment.
The same exceptional set works for all rows, source levels and thresholds. -/
theorem mask_representatives (hv : V ∈ T.copies d) :
    ∃ reps ⊆ V.times, reps.card ≤ (base D)^200 ∧ ∀ t ∈ V.times, ∃ r ∈ reps,
      T.position d t = T.position d r ∨
        ((∀ w, T.stopsHere y t w d ∧ T.stopsHere y r w d) ∧
          ∃ bad : Finset (T.Atom y), Demand.width (T.mesh y).mass bad ≤ 1/(base D:ℚ)^30 ∧
          ∀ x ∉ bad, (T.selection y d (T.period d t ((T.mesh y).rowId x))).mask.cutoff x =
            (T.selection y d (T.period d r ((T.mesh y).rowId x))).mask.cutoff x) := by
  by_cases hn : V.times.Nonempty
  · let P := T.testPartition y hv hn
    let C := (range (V.last+1)).image P.code
    let reps := C.image (fun c => Node.time hn (P.firstIndex c))
    refine ⟨reps,?_,card_image_le.trans (T.testPartition_count y hv hn),?_⟩
    · intro r hr
      obtain ⟨c,_,rfl⟩ := mem_image.mp hr
      exact Node.time_mem hn _
    intro t ht
    obtain ⟨l,hl,rfl⟩ := Node.time_surj hn ht
    let k := P.firstIndex (P.code l)
    have hc : P.code l ∈ C := mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hl))
    have hr : Node.time hn k ∈ reps := mem_image_of_mem _ hc
    obtain ⟨hk,he⟩ := P.first_index_spec (l := l) hl
    refine ⟨_,hr,?_⟩
    by_cases hm : P.coord k ∈ P.marked
    · left
      rw [← T.testPartition_coord y hv hn l,← T.testPartition_coord y hv hn k]
      exact (Partition.same_marked hm he).symm
    right
    have hu := (P.counters hk he hm).1
    exact ⟨fun w => ⟨T.testPartition_stop y hv hn hl hu w,
      T.testPartition_stop y hv hn (hk.trans hl) hm w⟩,T.testExceptions y hv hn k l,
      T.testExceptions_width y hv hn k l hk hl he hm,fun _ hx => T.test_cutoff y hv hn hk hx⟩
  · exact ⟨∅,empty_subset _,by simp,fun t ht => (hn ⟨t,ht⟩).elim⟩

end DSA.Parameters.Trial
