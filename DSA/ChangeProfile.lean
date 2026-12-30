/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeRow

@[expose] public section

/-!
# A change profile at a slot extended monotonically to the whole address line
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {X : Instance ι} {y : ι → ℝ} {S A : Finset ι}
    {w v : ι → ι → ℝ} {B H : ℝ} {i j : ι}


variable {b : ℕ}

theorem Single.subset {K : Finset ι} (h : Single X y A S b) (hk : K ⊆ A) :
    Single X y K S b :=
  fun t => (h t).restrict (filter_subset_filter _ hk) (fun _ _ _ _ _ => le_rfl)

structure Profile (X : Instance ι) (y : ι → ℝ) (A S : Finset ι) (b : ℕ) (t : ℚ) where
  z : ι → ℕ
  bound : ∀ i, z i ≤ b
  mono : ∀ i j, y i ≤ y j → z i ≤ z j
  strict : ∀ i ∈ A, ∀ j ∈ A, X.Active i t → X.Active j t → y i ≤ y j →
    bit S i ≠ bit S j → z i < z j

variable {t : ℚ}

theorem profile (hy : X.Fits y H) (h : Single X y A S b) (t : ℚ) :
    Nonempty (Profile X y A S b t) := by
  let p := (h t).potential
  let V := active X A t
  let f := fun i => ⌊p.z i⌋₊
  let z := fun i => (V.filter fun j => y j ≤ y i).sup f
  have arc (i : ι) (hi : i ∈ V) (j : ι) (hj : j ∈ V) (hij : y i ≤ y j) :
      p.z i + change S i j ≤ p.z j := by
    by_cases he : i = j
    · subst j; simp [change]
    have hm := X.meet_of_active (mem_filter.mp hi).2 (mem_filter.mp hj).2
    exact p.arc _ hi _ hj ⟨hm,by
      rcases hy.sep i j he hm with h₁|h₁ <;> linarith [X.height_pos i,X.height_pos j]⟩
  have eq (i : ι) (hi : i ∈ V) : z i = f i := by
    refine le_antisymm (Finset.sup_le ?_) (le_sup (f := f) (mem_filter.mpr ⟨hi,le_rfl⟩))
    intro j hj
    obtain ⟨hj,hle⟩ := mem_filter.mp hj
    exact Nat.floor_mono ((le_add_of_nonneg_right (change_nonneg _ _ _)).trans (arc _ hj _ hi hle))
  refine ⟨z,?_,?_,?_⟩
  · intro i
    apply Finset.sup_le
    intro j hj
    have hh := p.bound j (mem_filter.mp hj).1
    exact_mod_cast (Nat.floor_le hh.1).trans hh.2
  · intro i j hij
    apply Finset.sup_le
    intro k hk
    obtain ⟨hk,hle⟩ := mem_filter.mp hk
    exact le_sup (f := f) (mem_filter.mpr ⟨hk,hle.trans hij⟩)
  · intro i hi j hj ha hb hij hn
    have hi' : i ∈ V := mem_filter.mpr ⟨hi,ha⟩
    have hj' : j ∈ V := mem_filter.mpr ⟨hj,hb⟩
    have h' := arc i hi' j hj' hij
    rw [change,ite_eq_right hn] at h'
    rw [eq i hi',eq j hj']
    apply Nat.le_floor
    rw [Nat.cast_succ]
    exact (add_le_add_left (Nat.floor_le (p.bound _ hi').1) _).trans h'

theorem Profile.constant (p : Profile X y A S b t) (hi : i ∈ A) (hj : j ∈ A)
    (ha : X.Active i t) (hb : X.Active j t) (he : p.z i = p.z j) :
    bit S i = bit S j := by
  by_contra hn
  rcases le_total (y i) (y j) with hh|hh
  · exact (p.strict _ hi _ hj ha hb hh hn).ne he
  · exact (p.strict _ hj _ hi hb ha hh (Ne.symm hn)).ne he.symm

theorem Profile.combine {x z : ℚ} (p : Profile X y A S b x) (q : Profile X y A S b z)
    (he : p.z i + q.z i = p.z j + q.z j) : p.z i = p.z j ∧ q.z i = q.z j := by
  rcases le_total (y i) (y j) with hh|hh
  · have := p.mono _ _ hh
    have := q.mono _ _ hh
    omega
  · have := p.mono _ _ hh
    have := q.mono _ _ hh
    omega

end
end DSA.Batch.Change
