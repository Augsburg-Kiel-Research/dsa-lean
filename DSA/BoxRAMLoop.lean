/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMBatch

@[expose] public section

namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

theorem Grew.refl (m : Mem) (n : ℕ) (S : ℕ → Prop) : Grew S m m n :=
  ⟨(ReadOnly.refl m).toKeep,fun _ _ _ => rfl,Nat.le_add_right _ _,rfl,fun _ _ => rfl⟩

theorem Produces.stop (he : Term B I m e x) (hf : Term B I m f y)
    (ht : y ≤ x) (hk : 1 ≤ k) (hp : P m)
    (fa : Fit e := by decide) (fb : Fit f := by decide) :
    Produces B I (loop e f c) m k S P :=
  fun _ => ⟨m,(Runs.finish c he.1 hf.1 (by rw [he.2,hf.2];exact ht) fa fb).weaken hk,
    Grew.refl _ _ _,hp⟩

theorem Produces.cont (h : Produces B I c m n S P) (he : Term B I m e x)
    (hf : Term B I m f y) (ht : x < y) (hst : ∀ i, S i → T i)
    (hcost : n+1+j ≤ k)
    (h' : ∀ t, Grew S m t n → P t → Produces B I (loop e f c) t j T Q)
    (fa : Fit e := by decide) (fb : Fit f := by decide) :
    Produces B I (loop e f c) m k T Q := by
  intro hs
  obtain ⟨t,hu,hg,hp⟩ := h (hs.weaken (by omega))
  obtain ⟨u,hv,hh,hq⟩ := h' _ hg hp ((hs.weaken (show n+j ≤ k by omega)).next hg)
  have hexe := Runs.cont he.1 hf.1 (by rw [he.2,hf.2];exact ht) fa fb hu hv
  exact ⟨_,hexe.weaken hcost,(hg.trans hh).weaken (by omega)
    (fun _ hi => hi.elim (hst _) id),hq⟩

theorem Produces.both (h : Produces B I c m n S P) (g' : ∀ t, Grew S m t n →
    P t → Produces B I g t j T Q) (hc : n+j ≤ k) (hst : ∀ i, S i → T i) :
    Produces B I (c ▷ g) m k T Q :=
  (h.seq g').relax hc (fun _ hi => hi.elim (hst _) id)

theorem empty_buffer (B : ℕ) (I : Words) (m : Mem) (hd : Slot d := by decide) :
    Produces B I (blank d) m 6 (dest d) (fun u => Buffer B u d []) :=
  (blank_spec B I m hd).done (fun _ _ ht => ⟨ht,by simp⟩)

theorem Buffer.copy (h : Buffer B m a xs) (I : Words)
    (hd : Slot d := by decide) (ha : Fit (reg a) := by decide) :
    Produces B I (copyPtr a d) m 1 (dest d) (fun u => Buffer B u d xs) :=
  (copyPtr_spec h.toVector B I hd ha).done (fun _ _ ht => ⟨ht,h.bound⟩)

end DSA.RAM.UnitHeap
