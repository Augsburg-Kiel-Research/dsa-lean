/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Spacing

@[expose] public section

namespace DSA.Hardness.Trimming
open Finset

/-!
## Loss from trimming and deleting failed tests

Number positions of the old lists consecutively within each list, skipping
at least one number between lists. The protected positions on the two
sides are recorded separately. A surviving endpoint keeps its protection.
-/

def left (A P : Finset ℕ) : Finset ℕ :=
  A.filter fun i => i ∉ P ∧ (i = 0 ∨ i - 1 ∉ A)

def right (A Q : Finset ℕ) : Finset ℕ :=
  A.filter fun i => i ∉ Q ∧ i + 1 ∉ A

def ends (A P Q : Finset ℕ) : ℕ := (left A P).card + (right A Q).card

/-- Each exposed side loses its boundary position and the adjacent one
if it exists. Repeated deletions count only once. -/
def trim (A P Q : Finset ℕ) : Finset ℕ :=
  A.filter fun i => i ∉ left A P ∧ (i = 0 ∨ i-1 ∉ left A P) ∧
                    i ∉ right A Q ∧ i+1 ∉ right A Q

/-- A new exposed left end is two positions after an old exposed left end. -/
theorem trim_left (A P Q : Finset ℕ) :
    left (trim A P Q) P ⊆ (left A P).image (fun i => i+2) := by
  intro i hi
  obtain ⟨hit, hip, hprev⟩ := mem_filter.mp hi
  obtain ⟨hia, hil, hil', _, _⟩ := mem_filter.mp hit
  have hn : i ≠ 0 ∧ i-1 ∈ A := by
    by_contra! h
    exact hil (mem_filter.mpr ⟨hia, hip, or_iff_not_imp_left.mpr h⟩)
  have he : i - 1 ∉ trim A P Q := hprev.resolve_left hn.1
  have hr : i - 1 ∉ right A Q := by
    intro hg
    exact (mem_filter.mp hg).2.2 (by rw [Nat.sub_add_cancel (by omega)]; exact hia)
  have hm : ¬ (i-1 = 0 ∨ i-1-1 ∉ left A P) := by
    intro hh
    exact he (mem_filter.mpr ⟨hn.2, hil'.resolve_left hn.1, hh, hr,
      by rw [Nat.sub_add_cancel (by omega)]; exact (mem_filter.mp hit).2.2.2.1⟩)
  push Not at hm
  exact mem_image.mpr ⟨_, hm.2, by omega⟩

/-- The symmetric assertion for the right ends. -/
theorem trim_right (A P Q : Finset ℕ) :
    right (trim A P Q) Q ⊆ (right A Q).image (fun i => i-2) := by
  intro i hi
  obtain ⟨hit, hiq, hn⟩ := mem_filter.mp hi
  obtain ⟨hia, hil, _, hir, hir'⟩ := mem_filter.mp hit
  have he : i+1 ∈ A := by
    by_contra h
    exact hir (mem_filter.mpr ⟨hia, hiq, h⟩)
  have hl : i+1 ∉ left A P := by
    intro hg
    simpa [hia] using (mem_filter.mp hg).2.2
  have hm : i+1+1 ∈ right A Q := by
    by_contra h
    exact hn (mem_filter.mpr ⟨he, hl, .inr (by simpa using hil), hir', h⟩)
  exact mem_image.mpr ⟨_, hm, by omega⟩

theorem trim_ends (A P Q : Finset ℕ) : ends (trim A P Q) P Q ≤ ends A P Q :=
  Nat.add_le_add ((card_le_card (trim_left A P Q)).trans card_image_le)
    ((card_le_card (trim_right A P Q)).trans card_image_le)

theorem trim_size (A P Q : Finset ℕ) : A.card ≤ (trim A P Q).card + 2 * ends A P Q := by
  let L := left A P
  let R := right A Q
  have h : A ⊆ trim A P Q ∪ ((L ∪ L.image (fun i => i+1)) ∪ (R ∪ R.image (fun i => i-1))) := by
    intro i hi
    apply mem_union.mpr
    by_cases h₁ : i ∈ L
    · exact .inr (mem_union.mpr (.inl (mem_union.mpr (.inl h₁))))
    by_cases h₂ : i = 0 ∨ i-1 ∉ L
    · by_cases h₃ : i ∈ R
      · exact .inr (mem_union.mpr (.inr (mem_union.mpr (.inl h₃))))
      by_cases h₄ : i+1 ∈ R
      · exact .inr (mem_union.mpr (.inr (mem_union.mpr (.inr (mem_image.mpr ⟨_, h₄, rfl⟩)))))
      exact .inl (mem_filter.mpr ⟨hi, h₁, h₂, h₃, h₄⟩)
    push Not at h₂
    exact .inr (mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image.mpr ⟨_, h₂.2, by omega⟩)))))
  have b (S : Finset ℕ) (f : ℕ → ℕ) : (S ∪ S.image f).card ≤ S.card + S.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  apply (card_le_card h).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  apply (card_union_le _ _).trans
  exact (Nat.add_le_add (b L _) (b R _)).trans (by change L.card + L.card + (R.card + R.card) ≤ 2*(L.card+R.card); omega)

/-- Delete radius d about each failed position, including the position
itself. The radius is one for red and zero for blue. -/
def cut (A F : Finset ℕ) (d : ℕ) : Finset ℕ :=
  A \ F.biUnion (fun p => Ico (p-d) (p+d+1))

theorem cut_size (A F : Finset ℕ) (d : ℕ) :
    A.card ≤ (cut A F d).card + (2*d+1)*F.card := by
  let I := fun p : ℕ => Ico (p-d) (p+d+1)
  have he : (F.biUnion I).card ≤ (2*d+1)*F.card := by
    apply card_biUnion_le.trans
    have h : ∀ p ∈ F, (I p).card ≤ 2*d+1 := by
      intro p _
      unfold I
      rw [Nat.card_Ico]
      omega
    exact (sum_le_sum h).trans_eq (by simp [mul_comm])
  rw [← card_sdiff_add_card_inter A (F.biUnion I)]
  exact Nat.add_le_add_left ((card_le_card inter_subset_right).trans he) _

/-- Only the two positions immediately outside a deleted interval
can be newly exposed, even when intervals overlap. -/
theorem cut_ends (A P Q F : Finset ℕ) (d : ℕ) :
    ends (cut A F d) P Q ≤ ends A P Q + 2 * F.card := by
  have hl : left (cut A F d) P ⊆ left A P ∪ F.image (fun p => p+d+1) := by
    intro i hi
    obtain ⟨hit, hip, hprev⟩ := mem_filter.mp hi
    obtain ⟨hia, hn⟩ := mem_sdiff.mp hit
    apply mem_union.mpr
    by_cases h : i = 0 ∨ i-1 ∉ A
    · exact .inl (mem_filter.mpr ⟨hia, hip, h⟩)
    push Not at h
    have hb := hprev.resolve_left h.1
    rw [cut, mem_sdiff, not_and, not_not] at hb
    obtain ⟨p, hp, hx⟩ := mem_biUnion.mp (hb h.2)
    have ht := mem_Ico.mp hx
    have he : i ∉ Ico (p-d) (p+d+1) := fun h' => hn (mem_biUnion.mpr ⟨p, hp, h'⟩)
    rw [mem_Ico] at he
    exact .inr (mem_image.mpr ⟨p, hp, by omega⟩)
  have hr : right (cut A F d) Q ⊆ right A Q ∪ F.image (fun p => p-d-1) := by
    intro i hi
    obtain ⟨hit, hiq, hb⟩ := mem_filter.mp hi
    obtain ⟨hia, hn⟩ := mem_sdiff.mp hit
    apply mem_union.mpr
    by_cases h : i+1 ∈ A
    · rw [cut, mem_sdiff, not_and, not_not] at hb
      obtain ⟨p, hp, hx⟩ := mem_biUnion.mp (hb h)
      have ht := mem_Ico.mp hx
      have he : i ∉ Ico (p-d) (p+d+1) := fun h' => hn (mem_biUnion.mpr ⟨p, hp, h'⟩)
      rw [mem_Ico] at he
      exact .inr (mem_image.mpr ⟨p, hp, by omega⟩)
    exact .inl (mem_filter.mpr ⟨hia, hiq, h⟩)
  have bound (T U : Finset ℕ) {f : ℕ → ℕ} (h : T ⊆ U ∪ F.image f) :
      T.card ≤ U.card + F.card :=
    (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have := bound _ _ hl
  have := bound _ _ hr
  unfold ends
  omega

def keep (A P Q red blue : Finset ℕ) : Finset ℕ :=
  cut (cut (trim A P Q) red 1) blue 0

/-- N counts all parents, including unlisted ones. Each retained parent
gives three listed children. The two outside children inherit the two
sides of their parent and the middle child introduces no further ends. -/
theorem step (N : ℕ) (A P Q red blue : Finset ℕ) :
    3*N - 3*(keep A P Q red blue).card ≤
      3 * (N - A.card + 2 * ends A P Q + 3 * red.card + blue.card) ∧
    ends (keep A P Q red blue) P Q ≤ ends A P Q + 2 * red.card + 2 * blue.card := by
  unfold keep
  have := trim_size A P Q
  have := trim_ends A P Q
  have := cut_size (trim A P Q) red 1
  have := cut_ends (trim A P Q) P Q red 1
  have := cut_size (cut (trim A P Q) red 1) blue 0
  have := cut_ends (cut (trim A P Q) red 1) P Q blue 0
  omega

/-- Expand each retained parent in the proof lists into its three
consecutive children. Missing parent positions remain separators. -/
def children (S : Finset ℕ) : Finset ℕ :=
  S.biUnion fun p => Ico (3*p) (3*p+3)

def protectLeft (P : Finset ℕ) := P.image (fun i => 3*i)
def protectRight (Q : Finset ℕ) := Q.image (fun i => 3*i+2)

theorem card_children (S : Finset ℕ) : (children S).card = 3*S.card := by
  have hd : (↑S : Set ℕ).PairwiseDisjoint (fun p => Ico (3*p) (3*p+3)) := by
    intro p hp q hq hne
    refine disjoint_left.mpr ?_
    intro x hxp hxq
    have := mem_Ico.mp hxp
    have := mem_Ico.mp hxq
    omega
  unfold children
  rw [card_biUnion hd]
  simp [Nat.card_Ico, mul_comm]

theorem children_ends (S P Q : Finset ℕ) :
    ends (children S) (protectLeft P) (protectRight Q) ≤ ends S P Q := by
  have hl : left (children S) (protectLeft P) ⊆ protectLeft (left S P) := by
    intro i hi
    obtain ⟨hit, hip, hn⟩ := mem_filter.mp hi
    obtain ⟨p, hp, hx⟩ := mem_biUnion.mp hit
    have ht := mem_Ico.mp hx
    have he : 3*p = i := by
      by_contra h
      exact (hn.resolve_left (by omega)) (mem_biUnion.mpr ⟨p, hp, mem_Ico.mpr (by omega)⟩)
    refine mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, ?_, ?_⟩, he⟩
    · exact fun h => hip (mem_image.mpr ⟨p, h, he⟩)
    · apply or_iff_not_imp_left.mpr
      intro h h'
      exact (hn.resolve_left (by omega)) (mem_biUnion.mpr ⟨p-1, h', mem_Ico.mpr (by omega)⟩)
  have hr : right (children S) (protectRight Q) ⊆ protectRight (right S Q) := by
    intro i hi
    obtain ⟨hit, hiq, hn⟩ := mem_filter.mp hi
    obtain ⟨p, hp, hx⟩ := mem_biUnion.mp hit
    have ht := mem_Ico.mp hx
    have he : 3*p+2 = i := by
      by_contra h
      exact hn (mem_biUnion.mpr ⟨p, hp, mem_Ico.mpr (by omega)⟩)
    refine mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, ?_, ?_⟩, he⟩
    · exact fun h => hiq (mem_image.mpr ⟨p, h, he⟩)
    · exact fun h => hn (mem_biUnion.mpr ⟨p+1, h, mem_Ico.mpr (by omega)⟩)
  exact Nat.add_le_add ((card_le_card hl).trans card_image_le)
    ((card_le_card hr).trans card_image_le)

/-- The local inequalities for the lists obtained by actually expanding
the retained positions. -/
theorem expand_step (N : ℕ) (A P Q red blue : Finset ℕ) :
    let S := children (keep A P Q red blue)
    3*N - S.card ≤ 3 * (N - A.card + 2 * ends A P Q + 3 * red.card + blue.card) ∧
    ends S (protectLeft P) (protectRight Q) ≤ ends A P Q + 2 * red.card + 2 * blue.card := by
  obtain ⟨hu, he⟩ := step N A P Q red blue
  exact ⟨by rw [card_children]; exact hu, (children_ends _ _ _).trans he⟩

open Spacing

/-- Compose the discrete list operations with the geometric charging
argument. The round data identify the proof-list positions with the
indices of the scans, and the final scan records the candidate rooms. -/
theorem prefix_bound {K D B R z ℓ L m : ℕ}
    (hz : z ≤ ℓ) (hℓ : ℓ ≤ L) (hL : 0 < L)
    {u e : ℕ → ℕ} (hstart : u z + 3 * e z = 0)
    (rounds : ∀ i, z ≤ i → i < ℓ → ∃ (red blue : Scan K D 5) (A P Q : Finset ℕ),
      let a := 120 * L * 3 ^ (ℓ - i - 1)
      let S := children (keep A P Q (red.failed a) (blue.failed a))
      u i = 3^i - A.card ∧ e i = ends A P Q ∧
      u (i+1) = 3^(i+1) - S.card ∧ e (i+1) = ends S (protectLeft P) (protectRight Q))
    (s : Scan K D 1)
    (hB : ∀ p ∈ s.tested, (Ico (s.lo p) (s.hi p) ∩ s.busy 0).card = B)
    (hc : m ≤ s.tested.card + u ℓ + e ℓ)
    (hr : R = m - (s.tested.filter (fun p => s.hi p - s.lo p = B)).card) :
    R ≤ 2 * D := by
  refine scanned_prefix hz hℓ hL hstart ?_ s hB hc hr
  intro i hi hi'
  obtain ⟨red, blue, A, P, Q, hu, he, hu', he'⟩ := rounds i hi hi'
  refine ⟨red, blue, ?_⟩
  rw [hu', he', hu, he, pow_succ']
  exact expand_step _ A P Q _ _

end DSA.Hardness.Trimming
