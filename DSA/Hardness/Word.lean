/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Head
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace DSA.Hardness.Head
open Finset

/-- Read the jobs at distinct bottom addresses in increasing order. -/
def word (A : Finset ℕ) (tag : ℕ → Job) : Word := (A.sort (· ≤ ·)).map tag

/-- Sorting a block inside an otherwise empty interval preserves both
outside words. The labels inside the interval may change arbitrarily. -/
theorem word_block (fixed : Finset ℕ) (label : ℕ → Job) (l u : ℕ)
    (hlu : l ≤ u) (outside : ∀ i ∈ fixed, i < l ∨ u ≤ i)
    {A : Finset ℕ} {tag : ℕ → Job} (stay : ∀ i ∈ fixed, tag i = label i)
    (block : List ℕ) (order : block.SortedLT)
    (inside : ∀ i ∈ block, l ≤ i ∧ i < u)
    (support : ∀ i, i ∈ A ↔ i ∈ fixed ∨ i ∈ block) :
    word A tag = word (fixed.filter (· < l)) label ++ block.map tag ++
      word (fixed.filter (u ≤ ·)) label := by
  let L := fixed.filter (· < l)
  let R := fixed.filter (u ≤ ·)
  have hl (i : ℕ) (hi : i ∈ L.sort (· ≤ ·)) : i ∈ fixed ∧ i < l :=
    mem_filter.mp ((mem_sort _).mp hi)
  have hr (i : ℕ) (hi : i ∈ R.sort (· ≤ ·)) : i ∈ fixed ∧ u ≤ i :=
    mem_filter.mp ((mem_sort _).mp hi)
  have hs : A.sort (· ≤ ·) = L.sort (· ≤ ·) ++ block ++ R.sort (· ≤ ·) := by
    apply A.sortedLT_sort.eq_of_mem_iff
    · refine List.sortedLT_append.mpr ⟨List.sortedLT_append.mpr ⟨L.sortedLT_sort, order, ?_⟩,
        R.sortedLT_sort, ?_⟩
      · intro i hi j hj
        exact lt_of_lt_of_le (hl i hi).2 (inside j hj).1
      · intro i hi j hj
        apply lt_of_lt_of_le _ (hr j hj).2
        rcases List.mem_append.mp hi with h | h
        · exact lt_of_lt_of_le (hl i h).2 hlu
        · exact (inside i h).2
    · intro i
      rw [mem_sort, support, List.mem_append, List.mem_append]
      constructor
      · rintro (hi | hi)
        · rcases outside i hi with h | h
          · exact .inl (.inl ((mem_sort _).mpr (mem_filter.mpr ⟨hi,h⟩)))
          · exact .inr ((mem_sort _).mpr (mem_filter.mpr ⟨hi,h⟩))
        · exact .inl (.inr hi)
      · rintro ((hi | hi) | hi)
        · exact .inl (hl i hi).1
        · exact .inr hi
        · exact .inl (hr i hi).1
  unfold word
  rw [hs, List.map_append, List.map_append,
    List.map_congr_left (fun i hi => stay i (hl i hi).1),
    List.map_congr_left (fun i hi => stay i (hr i hi).1)]

/-- A head and waiting job occupy an interval between fixed jobs.
Replacing them by the three children with the blue child in the middle
induces one step of the address word, in either orientation. -/
theorem step_word (fixed : Finset ℕ) (label : ℕ → Job) (x y r s b w l u : ℕ)
    (hw : 0 < w) (outside : ∀ i ∈ fixed, i < l ∨ u ≤ i)
    (hx : l ≤ x ∧ x < u) (hy : l ≤ y ∧ y < u)
    (hr : l ≤ r ∧ r < u) (hs : l ≤ s ∧ s < u) (hb : l ≤ b ∧ b < u)
    (old : x+w ≤ y ∨ y+2*w ≤ x)
    (new : r+w ≤ b ∧ b+w ≤ s ∨ s+w ≤ b ∧ b+w ≤ r) :
    Step (word (Insert.insert x (Insert.insert y fixed))
            (fun i => if i = x then .head else if i = y then .waiting else label i))
         (word (Insert.insert r (Insert.insert s (Insert.insert b fixed)))
            (fun i => if i = r then .red else if i = s then .head
                      else if i = b then .blue else label i)) := by
  let L := word (fixed.filter (· < l)) label
  let R := word (fixed.filter (u ≤ ·)) label
  let oldTag (i : ℕ) : Job := if i = x then .head else if i = y then .waiting else label i
  let newTag (i : ℕ) : Job := if i = r then .red else if i = s then .head
                              else if i = b then .blue else label i
  have stay₁ : ∀ i ∈ fixed, oldTag i = label i := by
    intro i hi
    have := outside i hi
    simp [oldTag, show i ≠ x by omega, show i ≠ y by omega]
  have stay₂ : ∀ i ∈ fixed, newTag i = label i := by
    intro i hi
    have := outside i hi
    simp [newTag, show i ≠ r by omega, show i ≠ s by omega, show i ≠ b by omega]
  have hxy : y ≠ x := by omega
  have hsr : s ≠ r := by omega
  have hbr : b ≠ r := by omega
  have hbs : b ≠ s := by omega
  have hlo : l ≤ u := by omega
  have hp : ∃ a, word (Insert.insert x (Insert.insert y fixed)) oldTag =
      L ++ pair a ++ R := by
    have g := word_block fixed label l u hlo outside
      (A := Insert.insert x (Insert.insert y fixed)) stay₁
    rcases old with h | h
    · refine ⟨true, ?_⟩
      rw [g [x,y] (by simp [List.sortedLT_iff_pairwise]; omega)
        (by simp [hx, hy]) (by simp [or_comm, or_assoc])]
      simp [L, R, pair, oldTag, hxy]
    · refine ⟨false, ?_⟩
      rw [g [y,x] (by simp [List.sortedLT_iff_pairwise]; omega)
        (by simp [hx, hy]) (by simp [or_comm, or_assoc])]
      simp [L, R, pair, oldTag, hxy]
  have ht : ∃ a, word (Insert.insert r (Insert.insert s (Insert.insert b fixed))) newTag =
      L ++ triple a ++ R := by
    have g := word_block fixed label l u hlo outside
      (A := Insert.insert r (Insert.insert s (Insert.insert b fixed))) stay₂
    rcases new with h | h
    · refine ⟨true, ?_⟩
      rw [g [r,b,s] (by simp [List.sortedLT_iff_pairwise]; omega)
        (by simp [hr, hb, hs]) (by simp [or_comm, or_assoc])]
      simp [L, R, triple, newTag, hsr, hbr, hbs]
    · refine ⟨false, ?_⟩
      rw [g [s,b,r] (by simp [List.sortedLT_iff_pairwise]; omega)
        (by simp [hr, hb, hs]) (by simp [or_comm, or_left_comm, or_assoc])]
      simp [L, R, triple, newTag, hsr, hbr, hbs]
  obtain ⟨a, ha⟩ := hp
  obtain ⟨c, hc⟩ := ht
  rw [ha, hc]
  exact Step.replace L R a c

end DSA.Hardness.Head
