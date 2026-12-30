/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.AritySingleton

@[expose] public section

/-!
# Windows of singleton runs

Keep the separators fixed but allow their height d to differ from
the height w of the parents. Each selected window extends to the two
nearest separators or to the ends of the ambient chamber.
-/

namespace DSA.Hardness.Arity
open Finset Spacing

structure Windows (H w d : ℕ) (R B : Finset ℕ) where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  pos : 0 < w
  thick : 0 < d
  inside : ∀ x ∈ solo R B, lo x ≤ x ∧ x+w ≤ hi x
  top : ∀ x ∈ solo R B, hi x ≤ H
  left : ∀ x ∈ solo R B, lo x = 0 ∨ ∃ y ∈ B, y+d = lo x
  right : ∀ x ∈ solo R B, hi x = H ∨ hi x ∈ B
  clear : ∀ x ∈ solo R B, ∀ y ∈ B, y+d ≤ lo x ∨ hi x ≤ y

def windows (H w d : ℕ) (R B : Finset ℕ) (hw : 0 < w) (hd : 0 < d)
    (top : ∀ x ∈ R, x+w ≤ H)
    (sep : ∀ x ∈ R, ∀ y ∈ B, Separate x w y d) : Windows H w d R B := by
  let L (x : ℕ) := insert 0 ((bucket B x).image (· + d))
  let U (x : ℕ) := insert H (B.filter (fun y => x < y))
  have hl (x) : (L x).Nonempty := ⟨0,mem_insert_self _ _⟩
  have hu (x) : (U x).Nonempty := ⟨H,mem_insert_self _ _⟩
  let lo (x) := (L x).max' (hl x)
  let hi (x) := (U x).min' (hu x)
  have lm (x) : lo x = 0 ∨ ∃ y ∈ bucket B x, y+d = lo x :=
    (mem_insert.mp (show lo x ∈ L x from max'_mem _ _)).imp_right mem_image.mp
  have um (x) : hi x = H ∨ hi x ∈ B ∧ x < hi x :=
    (mem_insert.mp (show hi x ∈ U x from min'_mem _ _)).imp_right mem_filter.mp
  refine ⟨lo,hi,hw,hd,?_,fun x _ => min'_le (U x) H (mem_insert_self _ _),?_,?_,?_⟩
  · intro x hx
    have hr := (mem_solo.mp hx).1
    constructor
    · rcases lm x with e | ⟨y,hy,e⟩
      · omega
      obtain ⟨hb,lt⟩ := mem_bucket.mp hy
      rcases sep _ hr _ hb with h | h <;> omega
    · rcases um x with e | ⟨hb,lt⟩
      · exact (top x hr).trans_eq e.symm
      rcases sep _ hr _ hb with h | h <;> omega
  · intro x _
    exact (lm x).imp_right fun ⟨y,hy,e⟩ => ⟨y,(mem_bucket.mp hy).1,e⟩
  · intro x _
    exact (um x).imp_right And.left
  · intro x hx y hy
    rcases sep _ (mem_solo.mp hx).1 _ hy with h | h
    · right
      exact min'_le (U x) _ (mem_insert_of_mem (mem_filter.mpr ⟨hy,by omega⟩))
    · left
      exact le_max' (L x) _ (mem_insert_of_mem
        (mem_image_of_mem (· + d) (mem_bucket.mpr ⟨hy,by omega⟩)))

namespace Windows
variable {H w d : ℕ} {R B : Finset ℕ} (W : Windows H w d R B)

/-- A subsequent job placed without cutting through any separator
must be wholly in the window or wholly outside it. -/
theorem cut (x : ℕ) (hx : x ∈ solo R B) {p v : ℕ}
    (ht : p+v ≤ H) (sep : ∀ y ∈ B, Separate p v y d) :
    p+v ≤ W.lo x ∨ W.hi x ≤ p ∨ W.lo x ≤ p ∧ p+v ≤ W.hi x := by
  have := W.thick
  have left : p+v ≤ W.lo x ∨ W.lo x ≤ p := by
    rcases W.left x hx with e | ⟨y,hy,e⟩
    · omega
    rcases sep y hy with h | h <;> omega
  have right : W.hi x ≤ p ∨ p+v ≤ W.hi x := by
    rcases W.right x hx with e | h
    · omega
    rcases sep _ h with h | h <;> omega
  omega

theorem unique (x : ℕ) (hx : x ∈ solo R B) (y : ℕ) (hy : y ∈ R)
    (hl : W.lo x ≤ y) (hu : y < W.hi x) : y = x := by
  have := W.inside x hx
  have := W.pos
  have := W.thick
  apply (mem_solo.mp hx).2 y hy
  ext z
  rw [mem_bucket,mem_bucket]
  refine and_congr_right (fun hz => ?_)
  rcases W.clear x hx z hz with h | h <;> omega

theorem apart (x : ℕ) (hx : x ∈ solo R B) (y : ℕ) (hy : y ∈ solo R B) (hn : x ≠ y) :
    W.hi x ≤ W.lo y ∨ W.hi y ≤ W.lo x := by
  have h₁ := W.inside x hx
  have h₂ := W.inside y hy
  have := W.pos
  have := W.thick
  have ht := W.top x hx
  by_contra! h
  have yl : W.lo x ≤ y := by
    rcases W.left x hx with e | ⟨z,hz,e⟩
    · omega
    rcases W.clear y hy z hz with e | e <;> omega
  have yu : y < W.hi x := by
    rcases W.right x hx with e | hz
    · have := W.top y hy
      omega
    rcases W.clear y hy _ hz with e | e <;> omega
  exact hn (W.unique x hx y (mem_solo.mp hy).1 yl yu).symm

/-- Count a set of cells once over any subfamily of the windows. -/
theorem charge (v : Finset ℕ) {T : Finset ℕ} (sub : T ⊆ solo R B) :
    (∑ x ∈ T, (Ico (W.lo x) (W.hi x) ∩ v).card) ≤ v.card := by
  have ds : (↑T : Set ℕ).PairwiseDisjoint (fun x => Ico (W.lo x) (W.hi x) ∩ v) := by
    intro x hx y hy hn
    refine disjoint_left.mpr ?_
    intro z h h'
    have := mem_Ico.mp (mem_inter.mp h).1
    have := mem_Ico.mp (mem_inter.mp h').1
    rcases W.apart x (sub hx) y (sub hy) hn with e | e <;> omega
  exact (card_biUnion ds).symm.le.trans (card_le_card
    (biUnion_subset.mpr fun _ _ => inter_subset_right))

/-- If all cells are accounted for by parents, separators or vacancies,
the excess width of a singleton window comes entirely from vacancies. -/
theorem width (x : ℕ) (hx : x ∈ solo R B) (v : Finset ℕ)
    (top : ∀ y ∈ R, y+w ≤ H) (sep : ∀ y ∈ R, ∀ z ∈ B, Separate y w z d)
    (cover : ∀ z < H, z ∈ R.biUnion (fun y => Ico y (y+w)) ∨
      z ∈ B.biUnion (fun y => Ico y (y+d)) ∨ z ∈ v) :
    W.hi x - W.lo x ≤ w + (Ico (W.lo x) (W.hi x) ∩ v).card := by
  have sub : Ico (W.lo x) (W.hi x) ⊆ Ico x (x+w) ∪ (Ico (W.lo x) (W.hi x) ∩ v) := by
    intro z hz
    have := mem_Ico.mp hz
    rcases cover z (this.2.trans_le (W.top x hx)) with h | h | h
    · obtain ⟨y,hy,hz'⟩ := mem_biUnion.mp h
      have := mem_Ico.mp hz'
      have e := W.cut x hx (top y hy) (sep y hy)
      have eq := W.unique x hx y hy (by omega) (by omega)
      exact mem_union_left _ (eq ▸ hz')
    · obtain ⟨y,hy,hz'⟩ := mem_biUnion.mp h
      have := mem_Ico.mp hz'
      rcases W.clear x hx y hy with e | e <;> omega
    · exact mem_union_right _ (mem_inter.mpr ⟨hz,h⟩)
  have h := (card_le_card sub).trans (card_union_le _ _)
  simpa only [Nat.card_Ico,Nat.add_sub_cancel_left] using h

end Windows
end DSA.Hardness.Arity
