/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangePath

@[expose] public section

/-!
# Two-slot projection

Extend a potential for the vertices seen at either endpoint to the
entire strip. To the left take the largest score at x below the given
address, and on the right do the same at z. Arcs are monotone under
this extension, with their full charge preserved on visible arcs.
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {X : Instance ι} {y : ι → ℝ} {S A : Finset ι}
    {w v : ι → ι → ℝ} {B H : ℝ} {i j : ι}

variable {x z : ℚ}

def Visible (X : Instance ι) (x z : ℚ) (i : ι) := X.Active i x ∨ X.Active i z

def view (X : Instance ι) (A : Finset ι) (x z : ℚ) :=
  A.filter (Visible X x z)

def side (X : Instance ι) (x z : ℚ) (i : ι) := if X.stop i ≤ x then x else z

def Reaches (X : Instance ι) (x z : ℚ) (i : ι) :=
  ∃ t, X.Active i t ∧ (t ≤ x ∨ z ≤ t)

theorem side_endpoint (h : Reaches X x z i) (hn : ¬ Visible X x z i) :
    X.stop i ≤ x ∨ z < X.start i := by
  obtain ⟨t,ht,hl|hu⟩ := h
  · exact Or.inl (le_of_not_gt fun h => hn (Or.inl ⟨ht.1.trans hl,h⟩))
  · exact Or.inr (lt_of_not_ge fun h => hn (Or.inr ⟨h,hu.trans_lt ht.2⟩))

theorem seen_side (hx : x ≤ z) (h : Reaches X x z i) (hn : ¬Visible X x z i)
    (hm : X.Meet i j) (hj : Visible X x z j) : X.Active j (side X x z i) := by
  unfold side
  split
  · rename_i hl
    have hj' := hm.2.trans_le hl
    rcases hj with hj | hj
    · exact hj
    · exact ⟨hj'.le,hx.trans_lt hj.2⟩
  · rename_i hl
    have hu := (side_endpoint h hn).resolve_left hl
    rcases hj with hj | hj
    · exact ⟨hj.1.trans hx,hu.trans hm.1⟩
    · exact hj

theorem same_side (hx : x ≤ z) (h : Reaches X x z i) (hn : ¬Visible X x z i)
    (hm : X.Meet i j) (h' : Reaches X x z j) (hn' : ¬Visible X x z j) :
    side X x z i = side X x z j := by
  have ha := side_endpoint h hn
  have hb := side_endpoint h' hn'
  unfold side
  split <;> split
  · rfl
  · rcases hb with hh|hh <;> linarith [hm.2]
  · rcases ha with hh|hh <;> linarith [hm.1]
  · rfl

structure Extension (X : Instance ι) (y : ι → ℝ) (A : Finset ι)
    (x z : ℚ) (w : ι → ι → ℝ) (B : ℝ) where
  score : ι → ℝ
  bound : ∀ i ∈ A, 0 ≤ score i ∧ score i ≤ B
  mono : ∀ i ∈ A, ∀ j ∈ A, Arc X y i j → score i ≤ score j
  strict : ∀ i ∈ A, ∀ j ∈ A, Arc X y i j → Visible X x z i → Visible X x z j →
    score i + w i j ≤ score j

theorem projection (hx : x ≤ z) (hb : 0 ≤ B)
    (hw : ∀ i ∈ A, ∀ j ∈ A, Arc X y i j → 0 ≤ w i j)
    (h : ∀ i ∈ A, Reaches X x z i) (hp : Budget X y (view X A x z) w B) :
    Nonempty (Extension X y A x z w B) := by
  let p := hp.potential
  let set := fun i => {r : ℝ | r = 0 ∨ ∃ j ∈ view X A x z,
    X.Active j (side X x z i) ∧ y j < y i ∧ r = p.z j}
  let score := fun i => if Visible X x z i then p.z i else sSup (set i)
  have he (i : ι) : 0 ∈ set i := Or.inl rfl
  have hu (i : ι) : ∀ r ∈ set i, r ≤ B := by
    rintro r (rfl | ⟨j,hj,_,_,rfl⟩)
    · exact hb
    · exact (p.bound _ hj).2
  have bounded (i : ι) : BddAbove (set i) := ⟨B,hu i⟩
  have visible (i : ι) (hi : i ∈ A) (j : ι) (hj : j ∈ A) (ha : Arc X y i j)
      (h₁ : Visible X x z i) (h₂ : Visible X x z j) : p.z i ≤ p.z j :=
    (le_add_of_nonneg_right (hw i hi j hj ha)).trans
      (p.arc i (mem_filter.mpr ⟨hi,h₁⟩) j (mem_filter.mpr ⟨hj,h₂⟩) ha)
  refine ⟨⟨score,?_,?_,?_⟩⟩
  · intro i hi
    unfold score
    split
    · exact p.bound _ (mem_filter.mpr ⟨hi,by assumption⟩)
    · exact ⟨le_csSup (bounded i) (he i),csSup_le ⟨0,he i⟩ (hu i)⟩
  · intro i hi j hj ha
    unfold score
    split <;> split
    · exact visible i hi j hj ha (by assumption) (by assumption)
    · rename_i hv hn
      exact le_csSup (bounded j) (Or.inr ⟨i,mem_filter.mpr ⟨hi,hv⟩,
        seen_side hx (h j hj) hn (X.meet_symm ha.1) hv,ha.2,rfl⟩)
    · rename_i hn hv
      apply csSup_le ⟨0,he i⟩
      rintro r (rfl|⟨k,hk,hk',hy,rfl⟩)
      · exact (p.bound j (mem_filter.mpr ⟨hj,hv⟩)).1
      obtain ⟨hk,hv'⟩ := mem_filter.mp hk
      have hm := X.meet_of_active hk' (seen_side hx (h i hi) hn ha.1 hv)
      exact visible k hk j hj ⟨hm,hy.trans ha.2⟩ hv' hv
    · rename_i hn hn'
      have heq := same_side hx (h i hi) hn ha.1 (h j hj) hn'
      apply csSup_le_csSup (bounded j) ⟨0,he i⟩
      rintro r (rfl|⟨k,hk,hk',hy,rfl⟩)
      · exact he j
      exact Or.inr ⟨k,hk,heq ▸ hk',hy.trans ha.2,rfl⟩
  · intro i hi j hj ha hv hv'
    unfold score
    rw [ite_eq_left hv,ite_eq_left hv']
    exact p.arc _ (mem_filter.mpr ⟨hi,hv⟩) _ (mem_filter.mpr ⟨hj,hv'⟩) ha

end
end DSA.Batch.Change
