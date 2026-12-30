/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachineAux

@[expose] public section

/-!
# Joining the ordinary and auxiliary block lists

The input membership test selects the host and the lower offset.
Concatenating the block lists enumerates the corresponding tagged union
of boxes in the order used by the machine.
-/

namespace DSA.Machine.Boxing.Aux
open DSA.Box DSA.Machine.SweepTape Finset

variable {ι α β : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι} {S : Finset ι}
    {Y : Instance α} {Z : Instance β} {τ : ℚ} {tag : ι ↪ ℕ}
    {f : ↥(univ \ S) → α} {g : ↥S → β} {a : ↥(univ \ S) → ℚ} {b : ↥S → ℚ}
    {bs cs : List Block}

theorem joined (hy : Sweep.Expansion (Ordinary.restrictTo X (univ \ S)) Y (1+τ) f a)
    (hz : Sweep.Expansion (Ordinary.restrictTo X S) Z (1+τ) g b)
    (A : Catalog Y (subtag tag (univ \ S)) f a bs)
    (B : Catalog Z (subtag tag S) g b cs) :
    ∃ host offset, Sweep.Expansion X (combine Y Z) (1+τ) host offset ∧
      Nonempty (Catalog (combine Y Z) tag host offset (bs ++ cs)) := by
  let L : Layout X τ (univ \ S) Y := ⟨f,a,hy.contain,hy.range,hy.sep⟩
  let R : Layout X τ S Z := ⟨g,b,hz.contain,hz.range,hz.sep⟩
  let U := L.join R
  let full := fun i : ι => (⟨i,mem_univ i⟩ : ↥(univ : Finset ι))
  let p := fun i => U.host (full i)
  let q := fun i => U.offset (full i)
  have he : Sweep.Expansion X (combine Y Z) (1+τ) p q :=
    ⟨hy.nonneg,fun i => U.lifetime (full i),fun i => U.within (full i),
      fun i j h => U.sep (full i) (full j) (fun h' => h (congrArg Subtype.val h'))⟩
  refine ⟨p,q,he,⟨⟨A.ids.map .inl ++ B.ids.map .inr,?_,?_,Sum.elim A.members B.members,?_,?_⟩⟩⟩
  · exact List.nodup_append.mpr ⟨A.nodup.map Sum.inl_injective,
      B.nodup.map Sum.inr_injective,by simp⟩
  · rintro (c|c)
    · exact List.mem_append_left _ (List.mem_map_of_mem (A.all c))
    · exact List.mem_append_right _ (List.mem_map_of_mem (B.all c))
  · rintro (c|c) j z
    · change (j,z) ∈ A.members c ↔ _
      rw [A.assigned]
      constructor
      · rintro ⟨i,rfl,rfl,rfl⟩
        have hi := (mem_sdiff.mp i.property).2
        exact ⟨i,rfl,by simp [p,U,Layout.join,full,hi,L],by simp [q,U,Layout.join,full,hi,L]⟩
      · rintro ⟨i,rfl,hc,rfl⟩
        by_cases hi : i ∈ S
        · simp [p,U,Layout.join,full,hi] at hc
        · exact ⟨⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩,rfl,
            by simpa [p,U,Layout.join,full,hi,L] using hc,
            by simp [q,U,Layout.join,full,hi,L]⟩
    · change (j,z) ∈ B.members c ↔ _
      rw [B.assigned]
      constructor
      · rintro ⟨i,rfl,rfl,rfl⟩
        exact ⟨i,rfl,by simp [p,U,Layout.join,full,i.property,R],
          by simp [q,U,Layout.join,full,i.property,R]⟩
      · rintro ⟨i,rfl,hc,rfl⟩
        by_cases hi : i ∈ S
        · exact ⟨⟨i,hi⟩,rfl,by simpa [p,U,Layout.join,full,hi,R] using hc,
            by simp [q,U,Layout.join,full,hi,R]⟩
        · simp [p,U,Layout.join,full,hi] at hc
  · rw [List.map_append,List.map_map,List.map_map]
    exact congrArg₂ List.append A.contents B.contents

end DSA.Machine.Boxing.Aux
