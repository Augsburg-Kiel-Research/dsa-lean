/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityTime

@[expose] public section

/-!
# Rigidity of one successful odd-arity iteration

The set S consists of the cells available after reserving the requests
fixed throughout an iteration. We allow arbitrary holes in this set.
The merged block uses all but less than one unit, forcing every old
and new block into a single interval within S.
-/

namespace DSA.Hardness.Arity
open Finset Spacing
open Spacing.Division (Kind live Positions)
open Spacing.Division.Kind

variable {r b F x : ℕ} {S W : Finset ℕ} {A : Positions}

private theorem pair_merge {m n d : ℕ} (e : d=0 ∨ d=1) (h : 30*m+(33+d)*n = 63+d) :
    m=1 ∧ n=1 := by
  rcases e with rfl | rfl <;> omega

private theorem pair_head {m n d : ℕ} (e : d=0 ∨ d=1) (h : (21+d)*m+12*n = 33+d) :
    m=1 ∧ n=1 := by
  rcases e with rfl | rfl <;> omega

/-- The final stage has a 41-unit departure instead of a 42-unit
departure. Both tables force one copy of each arriving kind. -/
theorem counts (i : Stage r) (hW : F+22+(41+bonus i)*W.card = 21*r)
    (hm : ∀ z, F + (∑ k ∈ live z, size i k * (A k).card) = 21*r)
    (hp : (A parent).card = 1) :
    F + (63 + bonus i) = 21*r ∧ W.card = 1 ∧ ∀ k, (A k).card = 1 := by
  have h₀ := hm 0
  have h₁ := hm 1
  have h₂ := hm 2
  have h₃ := hm 3
  have h₄ := hm 4
  simp [live,size,hp] at h₀ h₁ h₂ h₃ h₄
  have h : bonus i = 0 ∨ bonus i = 1 := by unfold bonus; split <;> simp
  refine ⟨h₀,?_,?_⟩
  · rcases h with e | e <;> rw [e] at hW h₀ <;> omega
  obtain ⟨ten_one,eleven_one⟩ :=
    pair_merge (m := (A ten).card) (n := (A eleven).card) h (by omega)
  rw [eleven_one, mul_one] at h₂
  have pair : 21 * (A first).card + 9 * (A three).card = 30 := by omega
  have ones : (A first).card = 1 ∧ (A three).card = 1 := by
    clear * - pair
    omega
  obtain ⟨first_one,three_one⟩ := ones
  rw [first_one,three_one,mul_one,mul_one] at h₃
  obtain ⟨second_one,four_one⟩ :=
    pair_head (m := (A second).card) (n := (A four).card) h (by omega)
  rw [first_one,second_one,mul_one,mul_one] at h₄
  have last_one : (A last).card = 1 := by omega
  intro k
  cases k <;> assumption

/-- An available interval of length s leaves less than b free cells
elsewhere. Extend it to include every other available interval of
length at least b, without crossing a cell outside S. -/
theorem containing {z s : ℕ} (hb : 0 < b) (hS : S.card < s+b)
    (h : Ico z (z+s) ⊆ S) :
    ∃ l u : ℕ, Ico l u ⊆ S ∧ u < l+(s+b) ∧
      ∀ p d, b ≤ d → Ico p (p+d) ⊆ S → l ≤ p ∧ p+d ≤ u := by
  let L := insert z (S.filter (fun t => Ico t z ⊆ S))
  let R := insert (z+s) ((S.image (fun t => t+1)).filter (fun t => Ico (z+s) t ⊆ S))
  have hL : L.Nonempty := ⟨z,mem_insert_self _ _⟩
  have hR : R.Nonempty := ⟨z+s,mem_insert_self _ _⟩
  let l := L.min' hL
  let u := R.max' hR
  have hl : l ≤ z := min'_le L _ (mem_insert_self _ _)
  have hu : z+s ≤ u := le_max' R _ (mem_insert_self _ _)
  have left : Ico l z ⊆ S := by
    rcases mem_insert.mp (show l ∈ L from min'_mem L hL) with e | he
    · simp [e]
    · exact (mem_filter.mp he).2
  have right : Ico (z+s) u ⊆ S := by
    rcases mem_insert.mp (show u ∈ R from max'_mem R hR) with e | he
    · simp [e]
    · exact (mem_filter.mp he).2
  have free : Ico l u ⊆ S := by
    intro t ht
    have := mem_Ico.mp ht
    by_cases h₁ : t < z
    · exact left (mem_Ico.mpr (by omega))
    by_cases h₂ : t < z+s
    · exact h (mem_Ico.mpr (by omega))
    exact right (mem_Ico.mpr (by omega))
  have width := card_le_card free
  rw [Nat.card_Ico] at width
  refine ⟨l,u,free,by omega,?_⟩
  intro p d hd hf
  have meet : ¬ Disjoint (Ico z (z+s)) (Ico p (p+d)) := by
    intro he
    have hcard := card_le_card (union_subset h hf)
    rw [card_union_of_disjoint he,Nat.card_Ico,Nat.card_Ico] at hcard
    omega
  obtain ⟨t,ht,ht'⟩ := not_disjoint_iff.mp meet
  have := mem_Ico.mp ht
  have := mem_Ico.mp ht'
  constructor
  · by_cases e : z ≤ p
    · exact hl.trans e
    apply min'_le
    apply mem_insert_of_mem
    refine mem_filter.mpr ⟨hf (mem_Ico.mpr (by omega)),?_⟩
    intro j hj
    have := mem_Ico.mp hj
    exact hf (mem_Ico.mpr (by omega))
  · by_cases e : p+d ≤ z+s
    · exact e.trans hu
    apply le_max'
    apply mem_insert_of_mem
    refine mem_filter.mpr ⟨mem_image.mpr ⟨p+d-1,hf (mem_Ico.mpr (by omega)),by omega⟩,?_⟩
    intro j hj
    have := mem_Ico.mp hj
    exact hf (mem_Ico.mpr (by omega))

/-- The extra unit goes from the 34 to the head. We only need that
the extra height δ is nonnegative, so the final 33 works as well. -/
private theorem geometry {l u δ y f t m p : ℕ} (hu : u < l+64*b+δ)
    (hx : l ≤ x ∧ x+30*b ≤ u) (hy : l ≤ y ∧ y+(33*b+δ) ≤ u)
    (hf : l ≤ f ∧ f+21*b ≤ u) (ht : l ≤ t ∧ t+9*b ≤ u)
    (hm : l ≤ m ∧ m+(21*b+δ) ≤ u) (hp : l ≤ p ∧ p+21*b ≤ u)
    (hxy : Separate x (30*b) y (33*b+δ))
    (hfy : Separate f (21*b) y (33*b+δ)) (hty : Separate t (9*b) y (33*b+δ))
    (hft : Separate f (21*b) t (9*b))
    (hfm : Separate f (21*b) m (21*b+δ)) (htm : Separate t (9*b) m (21*b+δ))
    (hfp : Separate f (21*b) p (21*b)) (hmp : Separate m (21*b+δ) p (21*b)) :
    (f+21*b ≤ p ∧ p+21*b ≤ m) ∨ (m+(21*b+δ) ≤ p ∧ p+21*b ≤ f) := by
  unfold Separate at *
  rcases hxy with e | e
  · have h₁ : f+21*b ≤ y := by omega
    have h₂ : t+9*b ≤ y := by omega
    have h₃ : l+30*b ≤ m := by omega
    left
    omega
  · have h₁ : y+(33*b+δ) ≤ f := by omega
    have h₂ : y+(33*b+δ) ≤ t := by omega
    have h₃ : m+(21*b+δ)+30*b ≤ u := by omega
    right
    omega

/-- The gap is disjoint from all fixed jobs, including the children
finished earlier. It contains the old head, precisely one waiting
request or terminal, and all eight new blocks. At the final snapshot
the child of the opposite color is the middle one. -/
theorem ordered (i : Stage r) (hb : 0 < b) (hS : S.card < (21*r-F+1)*b)
    (hW : F+22+(41+bonus i)*W.card = 21*r)
    (hm : ∀ z, F + (∑ k ∈ live z, size i k * (A k).card) = 21*r)
    (hp : (A parent).card = 1)
    (hx : Ico x (x+22*b) ⊆ S)
    (hw : ∀ w ∈ W, Ico w (w+(41+bonus i)*b) ⊆ S)
    (ha : ∀ k, ∀ p ∈ A k, Ico p (p+size i k*b) ⊆ S)
    (hd : ∀ z, ∀ k ∈ live z, ∀ j ∈ live z, k ≠ j →
      ∀ p ∈ A k, ∀ q ∈ A j, Separate p (size i k*b) q (size i j*b)) :
    ∃ l u w : ℕ, ∃ p : Kind → ℕ, W = {w} ∧ (∀ k, A k = {p k}) ∧
      Ico l u ⊆ S ∧ u < l+(64+bonus i)*b ∧
      (l ≤ x ∧ x+22*b ≤ u) ∧ (l ≤ w ∧ w+(41+bonus i)*b ≤ u) ∧
      (∀ k, l ≤ p k ∧ p k+size i k*b ≤ u) ∧
      ((p first+21*b ≤ p last ∧ p last+21*b ≤ p second) ∨
       (p second+(21+bonus i)*b ≤ p last ∧ p last+21*b ≤ p first)) := by
  obtain ⟨eq,hW',one⟩ := counts i hW hm hp
  obtain ⟨w,ew⟩ := card_eq_one.mp hW'
  choose p ep using fun k => card_eq_one.mp (one k)
  have mem (k) : p k ∈ A k := by rw [ep]; exact mem_singleton_self _
  have wid : (21*r-F+1)*b = (63+bonus i)*b+b := by
    rw [show 21*r-F+1 = 63+bonus i+1 by omega,add_mul,one_mul]
  rw [wid] at hS
  obtain ⟨l,u,free,width,all⟩ := containing hb hS (ha parent _ (mem parent))
  have bounds (k) : l ≤ p k ∧ p k+size i k*b ≤ u := by
    have pos : 1 ≤ size i k := by cases k <;> simp [size] <;> omega
    exact all _ _ (by simpa using Nat.mul_le_mul_right b pos) (ha _ _ (mem k))
  have sep (z : Fin 5) (k j : Kind) (hk : k ∈ live z) (hj : j ∈ live z) (hne : k ≠ j) :=
    hd z k hk j hj hne _ (mem k) _ (mem j)
  rw [add_mul] at width
  refine ⟨l,u,w,p,ew,ep,free,by rw [add_mul]; omega,all _ _ (by omega) hx,
    all _ _ (by rw [add_mul]; omega) (hw w (by simp [ew])),bounds,?_⟩
  rw [add_mul]
  apply geometry (x := p ten) (y := p eleven) (t := p three) (l := l) (u := u) (by omega)
  · exact bounds ten
  · simpa only [size,add_mul] using bounds eleven
  · exact bounds first
  · exact bounds three
  · simpa only [size,add_mul] using bounds second
  · exact bounds last
  · simpa only [size,add_mul] using sep 1 ten eleven (by decide) (by decide) (by decide)
  · simpa only [size,add_mul] using sep 2 first eleven (by decide) (by decide) (by decide)
  · simpa only [size,add_mul] using sep 2 three eleven (by decide) (by decide) (by decide)
  · exact sep 2 first three (by decide) (by decide) (by decide)
  · simpa only [size,add_mul] using sep 3 first second (by decide) (by decide) (by decide)
  · simpa only [size,add_mul] using sep 3 three second (by decide) (by decide) (by decide)
  · exact sep 4 first last (by decide) (by decide) (by decide)
  · simpa only [size,add_mul] using sep 4 second last (by decide) (by decide) (by decide)

end DSA.Hardness.Arity
