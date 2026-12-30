/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMCut

@[expose] public section

namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

theorem Produces.step (h : Produces B I c m n S P) (hs : ∀ i, S i → T i)
    (hc : n ≤ k) (h' : ∀ t, Grew S m t n → P t → Produces B I g t (k-n) T Q) :
    Produces B I (c ▷ g) m k T Q :=
  (h.seq h').relax (by omega) (fun _ hi => hi.elim (hs _) id)

structure Params (B W n b s : ℕ) (X : Instance ℕ) (l r : ℕ → ℕ) (m : Mem) : Prop
    extends Input B W n X l r m where
  rows : m 132 = b
  strips : m 133 = s
  bp : 0 < b
  sp : 0 < s
  product : b*s ≤ W
  size : 2 ≤ W
  big : W^8 ≤ B

theorem Params.next (h : Params B W n b s X l r m) (hg : Grew S m t k)
    (hs : ∀ i, 128 ≤ i → i ≤ 133 → ¬ S i) :
    Params B W n b s X l r t :=
  ⟨h.preserve hg (by intro i hi hj;exact hs i hi (by omega)),
    hg.reg h.rows (hs _ (by decide) (by decide)),hg.reg h.strips (hs _ (by decide) (by decide)),
    h.bp,h.sp,h.product,h.size,h.big⟩

theorem Labels.take (h : Labels n xs) (i : ℕ) : Labels n (xs.take i) :=
  h.sublist (List.take_sublist _ _)

theorem Labels.drop (h : Labels n xs) (i : ℕ) : Labels n (xs.drop i) :=
  h.sublist (List.drop_sublist _ _)

def traffic (W i : ℕ) := unitCost W * (i+1)

theorem traffic_le (hi : i ≤ j) : traffic W i ≤ traffic W j :=
  Nat.mul_le_mul_left _ (Nat.succ_le_succ hi)

theorem traffic_len (W n : ℕ) : n+1 ≤ traffic W n :=
  Nat.le_mul_of_pos_left _ (unit_pos W)

theorem sort_traffic (W : ℕ) (hi : i ≤ j) : sortCost i W 1 ≤ 49*traffic W j := by
  apply (sort_bound W i).trans
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (traffic_le hi)

/-- Materialize both reserves and both cursor orders. -/
def extremes :=
  startSort 146 150 ▷ truncate 150 151 ▷ remainder 150 152 ▷
  stopSort 152 153 ▷ truncate 153 154 ▷ remainder 153 155 ▷
  paste 151 154 156 ▷ startSort 155 157

structure Extremes (X : Instance ℕ) (b s : ℕ) (xs : List ℕ) (t : Mem) : Prop where
  right : Vector t 155 (Strips.rest X b s xs)
  reserve : Vector t 156 (Box.cohort X b s xs).residual
  left : Vector t 157 ((Box.byStart X).sort (Strips.rest X b s xs))

theorem extremes_spec (h : Params B W n b s X l r m) (hx : Vector m 146 xs)
    (hl : Labels n xs) (I : Words) :
    Produces B I extremes m (300*traffic W xs.length) (zone 150 157) (Extremes X b s xs) := by
  let z := b*s*s
  let ys := (Box.byStart X).sort xs
  let zs := (Box.byStop X).sort (ys.drop z)
  have hy : Labels n ys := hl.perm ((Box.byStart X).perm _)
  have hz : Labels n zs := (hy.drop z).perm ((Box.byStop X).perm _)
  have h₀ : ys.length = xs.length := ((Box.byStart X).perm _).length_eq
  have h₁ : (ys.drop z).length ≤ xs.length := by simp [h₀]
  have h₂ : zs.length ≤ xs.length := ((Box.byStop X).perm _).length_eq.le.trans h₁
  have h₃ : (zs.drop z).length ≤ xs.length := (List.drop_sublist _ _).length_le.trans h₂
  have ht := traffic_len W xs.length
  have ht₀ := sort_traffic W (le_refl xs.length)
  have ht₁ := sort_traffic W h₁
  have ht₂ := sort_traffic W h₃
  have ht₃ := (List.take_sublist z ys).length_le
  have ht₄ := (List.take_sublist z zs).length_le
  unfold extremes
  refine (startSort_spec (d:=150) h.toInput hx hl I).step
    (by unfold zone changes dest;omega) (by omega) ?_
  intro m₁ g₁ y₁
  have p₁ := h.next g₁ (by unfold changes dest;omega)
  change Vector m₁ 150 ys at y₁
  refine (truncate_spec (d:=151) y₁ (h.small hy) p₁.rows p₁.strips I).step
    (by unfold zone dest;omega) (by unfold tabCost;omega) ?_
  intro m₂ g₂ y₂
  have p₂ := p₁.next g₂ (by unfold dest;omega)
  refine (remainder_spec (d:=152) (g₂.vector y₁ (by decide)) (h.small hy) p₂.rows p₂.strips I).step
    (by unfold zone dest;omega) (by unfold tabCost;omega) ?_
  intro m₃ g₃ y₃
  have p₃ := p₂.next g₃ (by unfold dest;omega)
  change Vector m₃ 152 (ys.drop z) at y₃
  refine (stopSort_spec (d:=153) p₃.toInput y₃ (hy.drop z) I).step
    (by unfold zone changes dest;omega) (by unfold tabCost;omega) ?_
  intro m₄ g₄ y₄
  have p₄ := p₃.next g₄ (by unfold changes dest;omega)
  change Vector m₄ 153 zs at y₄
  refine (truncate_spec (d:=154) y₄ (h.small hz) p₄.rows p₄.strips I).step
    (by unfold zone dest;omega) (by unfold tabCost;omega) ?_
  intro m₅ g₅ y₅
  have p₅ := p₄.next g₅ (by unfold dest;omega)
  refine (remainder_spec (d:=155) (g₅.vector y₄ (by decide)) (h.small hz) p₅.rows p₅.strips I).step
    (by unfold zone dest;omega) (by unfold tabCost;omega) ?_
  intro m₆ g₆ y₆
  have p₆ := p₅.next g₆ (by unfold dest;omega)
  have y₂' := g₆.vector (g₅.vector (g₄.vector (g₃.vector y₂ (by decide)) (by decide))
    (by decide)) (by decide)
  change Vector m₆ 151 (ys.take z) at y₂'
  change Vector m₆ 155 (zs.drop z) at y₆
  have y₅' : Vector m₆ 154 (zs.take z) := g₆.vector y₅ (by decide)
  refine (paste_spec (d:=156) y₂' y₅' (h.small (hy.take z)) (h.small (hz.take z)) I).step
    (by unfold zone dest;omega) (by unfold tabCost;omega) ?_
  intro m₇ g₇ y₇
  have p₇ := p₆.next g₇ (by unfold dest;omega)
  have y₆' := g₇.vector y₆ (by decide)
  refine (startSort_spec (d:=157) p₇.toInput y₆' (hz.drop z) I).weaken
    (by unfold tabCost;omega) (by unfold zone changes dest;omega) ?_
  exact fun _ hg h' => ⟨hg.vector y₆' (by decide),hg.vector y₇ (by decide),h'⟩

end DSA.RAM.UnitHeap
