/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxMultiBounds
public import DSA.BoxRAMLoop

@[expose] public section

/-!
# Controller registers

The input is saved at 191–193 while 128–130 point to temporary
endpoint arrays. Parameters, band numbers, denominator classes
and job labels are cached at 194–198. The current column lives at
200–205 and the completed columns at 210–214.
-/
namespace DSA.RAM.UnitHeap.Multi
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B W i j k d a x y w : ℕ} {D : Data B W} {P : Pool W} {S : ℕ → Prop}
    {m t : Mem} {I : Words} {f : ℕ → ℕ} {e : E} {c : Cmd}

structure Saved (D : Data B W) (m : Mem) : Prop where
  left : Vector m 191 (fields D.n D.l)
  right : Vector m 192 (fields D.n D.r)
  count : m 193 = D.n
  width : m 131 = W
  scale : m 222 = D.s

structure Ready (D : Data B W) (m : Mem) : Prop extends Saved D m where
  param : m 194 = D.p
  maximum : m 195 = D.M
  band : Vector m 196 (fields D.n D.band)
  col : Vector m 197 (fields D.n D.col)
  jobs : Vector m 198 (List.range D.n)

structure Local (D : Data B W) (P : Pool W) (m : Mem) : Prop where
  left : Vector m 200 (fields P.deck.size P.deck.l)
  right : Vector m 201 (fields P.deck.size P.deck.r)
  host : Vector m 202 (fields D.n P.host)
  num : Vector m 203 (fields D.n P.num)

structure Global (D : Data B W) (P : Pool W) (m : Mem) : Prop where
  left : Vector m 210 (fields P.deck.size P.deck.l)
  right : Vector m 211 (fields P.deck.size P.deck.r)
  host : Vector m 212 (fields D.n P.host)
  num : Vector m 213 (fields D.n P.num)
  den : Vector m 214 (fields D.n P.den)

def Export (c : Cmd) : Prop :=
  ∀ {B W} {D : Data B W} {P : Pool W} {m : Mem}, Bounds D → Ready D m →
    Global D P m → Done D (4*D.p) P → ∀ {row}, Coloring P.deck.X P.deck.size row →
    Vector m 224 (fields P.deck.size row) → ∀ I : Words,
    Produces B I c m (D.fee / 2) (dest 224) (Answer D.n D.τ D.X)

theorem Bounds.wb (h : Bounds D) : W ≤ B := by have := h.space;omega

theorem Bounds.nb (h : Bounds D) : D.n ≤ B := by have := h.space;have := h.count;omega

theorem Bounds.jb (h : Bounds D) : D.J ≤ B :=
  (Nat.size_le.mpr Nat.lt_two_pow_self).trans (h.precision.trans h.wb)

theorem Bounds.pb (h : Bounds D) : D.p ≤ B := by have := h.param;have := h.space;omega

theorem Bounds.kb (h : Bounds D) (hk : k ≤ 4*D.p) : k ≤ B :=
  (hk.trans h.param).trans h.wb

theorem Bounds.pow (h : Bounds D) (hj : j ≤ D.J) : 2^j ≤ B :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) hj).trans (h.dyadic.trans h.wb)

theorem Bounds.db (h : Bounds D) : D.maxDen ≤ B := h.denominator.trans h.wb

theorem Ready.keep (h : Ready D m) (hg : Grew S m t w)
    (hs : ∀ i, 191 ≤ i → i ≤ 198 → ¬ S i) (hw : ¬ S 131 := by decide)
    (hp : ¬ S 222 := by decide) : Ready D t :=
  ⟨⟨hg.vector h.left (hs _ (by decide) (by decide)),
    hg.vector h.right (hs _ (by decide) (by decide)),
    hg.reg h.count (hs _ (by decide) (by decide)),hg.reg h.width hw,hg.reg h.scale hp⟩,
    hg.reg h.param (hs _ (by decide) (by decide)),
    hg.reg h.maximum (hs _ (by decide) (by decide)),
    hg.vector h.band (hs _ (by decide) (by decide)),
    hg.vector h.col (hs _ (by decide) (by decide)),
    hg.vector h.jobs (hs _ (by decide) (by decide))⟩

theorem Local.keep (h : Local D P m) (hg : Grew S m t w)
    (hs : ∀ i, 200 ≤ i → i ≤ 203 → ¬ S i) : Local D P t :=
  ⟨hg.vector h.left (hs _ (by decide) (by decide)),
    hg.vector h.right (hs _ (by decide) (by decide)),
    hg.vector h.host (hs _ (by decide) (by decide)),
    hg.vector h.num (hs _ (by decide) (by decide))⟩

theorem Global.keep (h : Global D P m) (hg : Grew S m t w)
    (hs : ∀ i, 210 ≤ i → i ≤ 214 → ¬ S i) : Global D P t :=
  ⟨hg.vector h.left (hs _ (by decide) (by decide)),
    hg.vector h.right (hs _ (by decide) (by decide)),
    hg.vector h.host (hs _ (by decide) (by decide)),
    hg.vector h.num (hs _ (by decide) (by decide)),
    hg.vector h.den (hs _ (by decide) (by decide))⟩

end DSA.RAM.UnitHeap.Multi
