/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupStage

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block


namespace Frames

variable {ι γ β : Type} {X : Instance ι} {τ : ℚ} {tag : ι ↪ ℕ}
    {Y : Instance γ} {Z : Instance β} {m n : Mem} {a b k w d B : ℕ} {S J : Finset ι}
    {e : γ ≃ Fin a} {g : β ≃ Fin b}
open DSA.Box (Layout)
open DSA.Box.Auxiliary Finset

structure Coordinates (l : Layout X τ S Y) (tag : ι ↪ ℕ)
    (w k : ℕ) (e : γ ≃ Fin a) (m : Mem) : Prop where
  start : ∀ j, Code w (Y.start j) (m (loc 12 (k+(e j).val)))
  stop : ∀ j, Code w (Y.stop j) (m (loc 13 (k+(e j).val)))
  host : ∀ i, m (loc 9 (tag i.val)) = k+(e (l.host i)).val
  pos : ∀ i : ↥S, 0 < m (loc 10 (tag i.val))
  relative : ∀ i, Code (m (loc 10 (tag i.val))) (l.offset i) (m (loc 11 (tag i.val)))

def both (e : γ ≃ Fin a) (g : β ≃ Fin b) :=
  (Equiv.sumCongr e g).trans finSumFinEquiv

theorem Coordinates.join [DecidableEq ι] {l : Layout X τ (J \ S) Y}
    {u : Layout X τ S Z} (h : Coordinates l tag w 0 e m) (p : Coordinates u tag w a g m) :
    Coordinates (l.join u) tag w 0 (both e g) m := by
  constructor
  · rintro (j|j)
    · exact h.start j
    · rw [zero_add];exact p.start j
  · rintro (j|j)
    · exact h.stop j
    · rw [zero_add];exact p.stop j
  · intro i
    by_cases hi : i.val ∈ S
    · simp only [Layout.join,hi,↓reduceDIte,zero_add]
      exact p.host ⟨_,hi⟩
    · simp only [Layout.join,hi,↓reduceDIte]
      exact h.host ⟨_,mem_sdiff.mpr ⟨i.property,hi⟩⟩
  · intro i
    by_cases hi : i.val ∈ S
    · exact p.pos ⟨_,hi⟩
    · exact h.pos ⟨_,mem_sdiff.mpr ⟨i.property,hi⟩⟩
  · intro i
    by_cases hi : i.val ∈ S
    · simp only [Layout.join,hi,↓reduceDIte]
      exact p.relative ⟨_,hi⟩
    · simp only [Layout.join,hi,↓reduceDIte]
      exact h.relative ⟨_,mem_sdiff.mpr ⟨i.property,hi⟩⟩

theorem coordinates_aux {D : AuxCatalogue.Data ι B} {f : D.Index}
    (ho : AuxCatalogue.Output D m f) :
    ∃ l : Layout D.X D.τ D.S (intervals D.X D.S D.r D.pos),
      Coordinates l D.tag D.w D.off f m := by
  let host := fun i : ↥D.S =>
    (⟨component D.X D.S D.r i,mem_components.mpr ⟨i,i.property,rfl⟩⟩ : D.Box)
  have hm (i : ↥D.S) : i.val ∈ (host i).val := component_self D.X D.r i.property
  choose y hy hf using ho.inside
  let l : Layout D.X D.τ D.S (intervals D.X D.S D.r D.pos) :=
    ⟨host,fun i => y (host i) i,fun i _ ha => (active_iff _ _ _).mpr ⟨i,hm i,ha⟩,
      fun i => ⟨(hy _).bottom i (mem_toList.mpr (hm i)),(hy _).top i (mem_toList.mpr (hm i))⟩,
      by
        intro i j hne hmeet he
        rw [he]
        exact (hy _).sep i (mem_toList.mpr (he ▸ hm i)) j (mem_toList.mpr (hm j))
          (fun he' => hne (Subtype.ext he')) hmeet⟩
  exact ⟨l,fun j => (ho.records j).start,fun j => (ho.records j).stop,
    fun i => (ho.records _).host _ (hm i),fun i => (hf _ _ (hm i)).1,fun i => (hf _ _ (hm i)).2⟩

end Frames
end DSA.RAM.Grouping
