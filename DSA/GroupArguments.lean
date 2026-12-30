/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupRelabel

@[expose] public section

namespace DSA.RAM.Grouping.Bridge
open Exact Exact.Term AuxCatalogue
open scoped DSA.RAM.Block

variable {B a b k l d i j y x q w : ℕ} {m n t v : Mem} {I : Words}
    {ι : Type} {D : AuxCatalogue.Data ι B} {p : D.Group} {xs : List ι}

open UnitHeap.Multi
variable {c : Cmd}


structure Suitable (D : AuxCatalogue.Data ι B) (q : ℕ) : Prop extends Room D q where
  upper : D.τ ≤ 1/1000
  resolution : q = ⌈D.τ⁻¹⌉₊
  tiny : ∀ i ∈ D.S, D.X.height i ≤ D.τ^40
  load : ∀ (C : D.Box) u, Box.amount D.X C.val.toList u ≤ D.τ^18

theorem PlacedAt.vector {ys : List ℕ} (h : PlacedAt n a ys) (ht : ∀ i, 256 ≤ i → t i = n i)
    (ha : 256 ≤ a) (hj : a+ys.length+1 ≤ t 0) (hd : t d = a)
    (hs : UnitHeap.Slot d := by decide) : UnitHeap.Vector t d ys := by
  refine ⟨hs,?_⟩
  rw [hd]
  exact ⟨ha,by omega,(ht a ha).trans h.len,fun i hi => (ht _ (by omega)).trans (h.elems i hi)⟩

theorem args (r : Suitable D q) (hl : Local D p.members m l) (hf : Fields D m)
    (hs : SavedInput D p.members m n) (ht : Header D p.members.length q (m 0) t)
    (high : ∀ i, 256 ≤ i → t i = n i) :
    Args B (width D q) p.members.length D.s q D.h D.τ (ranked p) (valAt p m 3)
      (valAt p m 4) (valAt p m 2) t := by
  have hk : p.members.length ≤ D.n := by have := hl.range;have := D.len;omega
  have hc : base D q ≤ width D q := r.pad
  unfold base at hc
  have hw : D.h ≤ width D q := by omega
  have lo (i : ℕ) : 256 ≤ atVector D.a p.members.length i := (Nat.le_add_left _ _).trans (afterAt ..)
  have endAt (d j : ℕ) (hj : j < 3) : atVector D.a p.members.length j +
      (values D p.members m d).length + 1 ≤ t 0 := by
    rw [ht.top,bound_next,startTop]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _
  refine ⟨⟨⟨?_,?_,ht.count,ht.width⟩,ranked_spec hf p,by omega,r.word,?_⟩,?_,ht.parameter,
    ht.denominator,?_,fun i _ => hf.weight _,fun i _ => hf.ends _,p.pos,D.scale,D.pos,r.upper,
    r.resolution,?_,?_,r.width_low hk,r.large⟩
  · rw [fields_eq]
    exact hs.first.vector high (lo 0) (endAt 3 0 (by decide)) ht.first
  · rw [fields_eq]
    exact hs.last.vector high (lo 1) (endAt 4 1 (by decide)) ht.last
  · intro i _
    have hv := (ranked p).valid i
    rw [(ranked_spec hf p).start,(ranked_spec hf p).stop] at hv
    have hu : valAt p m 4 i ≤ width D q := (hf.ends _).trans hw
    exact ⟨(show valAt p m 3 i < valAt p m 4 i by exact_mod_cast hv).trans_le hu,hu⟩
  · rw [fields_eq]
    exact hs.size.vector high (lo 2) (endAt 2 2 (by decide)) ht.scale
  · rw [ht.target];exact hf.cap
  · intro i _
    exact r.tiny _ (Box.Auxiliary.component_of p.label.property (p.mem.mp (old_mem p i))).1
  · intro u;rw [live];exact r.load _ _

theorem space (r : Suitable D q) (hl : Local D p.members m l) (free : Fresh B m)
    (hs : SavedInput D p.members m n) (ht : Header D p.members.length q (m 0) t)
    (high : ∀ i, 256 ≤ i → t i = n i) :
    UnitHeap.Space B t (rate q (width D q)*p.members.length) := by
  have ha := r.address
  have hk : p.members.length ≤ D.n := by have := hl.range;have := D.len;omega
  have hb := r.allocate hk
  have hi : 256 ≤ startTop D.a p.members.length := (Nat.le_add_left _ _).trans (afterAt ..)
  refine ⟨ht.top.symm ▸ hi,ht.boundary,by rw [ht.top];exact hb,?_⟩
  intro i hj
  rw [high _ (by omega),hs.after _ (by omega),free i hj]

end DSA.RAM.Grouping.Bridge
