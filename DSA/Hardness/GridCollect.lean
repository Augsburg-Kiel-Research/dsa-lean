/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.GridCollectSlots
public import DSA.Hardness.GridBand

@[expose] public section

/-!
## Returning the chamber gaps to global addresses

A selected local room is bounded by a blue interval or a chamber
endpoint on either side. Both are uncrossable for suffix requests.
Translating the selected rooms back to their original addresses
preserves the sum of their counts because the chambers are disjoint.
-/

namespace DSA.Hardness.Grid
open Finset Prefix Spacing

namespace Chamber
variable {w : ℕ} (c : Chamber) {blue A : Finset ℕ}

theorem room_cut (hw : 0 < w) (g : Gaps c.span w (c.between blue) A)
    {p x v : ℕ} (hp : p ∈ A) (ends : c.cut x v)
    (clear : ∀ b ∈ blue, Separate x v b w) :
    Separate x v (c.lo+p) w ∨ c.lo+p ≤ x ∧ x+v ≤ c.lo+p+w := by
  have top := g.top p hp
  unfold span at top
  have before : x < c.lo+p → x+v ≤ c.lo+p := by
    intro h
    rcases g.left p hp with h0 | ⟨b,hb,eq⟩
    · unfold cut at ends
      omega
    · have := clear _ (c.mem.mp hb).2
      unfold Separate at this
      omega
  have after : c.lo+p+w < x+v → c.lo+p+w ≤ x := by
    intro h
    rcases g.right p hp with he | hb
    · unfold cut at ends
      unfold span at he
      omega
    · have := clear _ (c.mem.mp hb).2
      unfold Separate at this
      omega
  unfold Separate
  omega

end Chamber

namespace Band
variable {ι J I : Type} [Fintype ι] [Fintype J] [Fintype I] {H w D m : ℕ}
  {B : Band ι H} {P : Prefix J} {S : Prefix I} {z : J ⊕ I → ℕ}

private def translate (B : Band ι H) (A : ι → Finset ℕ) (i : ι) :=
  (A i).image (fun x => (B.c i).lo+x)

private theorem translates_card {X : Finset ℕ} {A : ι → Finset ℕ}
    (sub : ∀ i, A i ⊆ (B.c i).between X) :
    (univ.biUnion (translate B A)).card = ∑ i, (A i).card := by
  have ds : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint (translate B A) := by
    intro i _ j _ ne
    refine disjoint_left.mpr ?_
    intro z hz h'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,e⟩ := mem_image.mp h'
    have h₁ := ((B.c i).mem.mp (sub i hx)).1
    have h₂ := ((B.c j).mem.mp (sub j hy)).1
    unfold Chamber.span at h₁ h₂
    have := B.dis i j ne
    omega
  rw [card_biUnion ds]
  exact sum_congr rfl fun _ _ => card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)

theorem collect (hp : (P.splice S).Packed z H) (h : B.Safe (P.splice S) z)
    (hu : P.Uniform w) (hw : 0 < w) (hm : m = (reds P).card)
    (total : H = B.walls.card + Fintype.card P.Last*w + D)
    (A : ι → Finset ℕ)
    (g : ∀ i, Gaps (B.c i).span w ((B.c i).between (P.side (fun j => z (.inl j)) false)) (A i) ∧
      A i ⊆ (B.c i).between (P.side (fun j => z (.inl j)) true)) :
    ∃ R : Finset ℕ, R.card = ∑ i, (A i).card ∧ Capacity S (fun j => z (.inr j)) R m D w := by
  obtain ⟨hl,hr,clear⟩ := (P.splice_packed_iff S hu).mp hp
  let s := P.line hw hu hl
  let R := univ.biUnion (translate B A)
  have sub : R ⊆ s.red := by
    intro x hx
    obtain ⟨i,_,hxi⟩ := mem_biUnion.mp hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hxi
    exact ((B.c i).mem.mp ((g i).2 hp)).2
  have count : s.red.card = m := (P.side_count hl true).trans hm.symm
  have size : H = B.walls.card + s.all.card*w + D := by
    rw [show s.all.card = Fintype.card P.Last from P.line_card hw hu hl]
    exact total
  have free : ∀ x ∈ s.all, ∀ u ∈ Ico x (x+w), u ∉ B.walls := by
    intro x hx
    obtain ⟨j,rfl⟩ := P.mem_sides.mp hx
    rw [← hu j]
    exact h.free (.inl j.val)
  refine ⟨R,translates_card (fun i => (g i).2),
    Capacity.of_line s B.walls R count sub B.sub size free hr
      (fun i => h.free (.inr i)) clear ?_⟩
  intro i x hx
  obtain ⟨k,_,hxk⟩ := mem_biUnion.mp hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hxk
  exact (B.c k).room_cut hw (g k).1 hp (h.endpts k (.inr i)) (clear i)

end Band
end DSA.Hardness.Grid
