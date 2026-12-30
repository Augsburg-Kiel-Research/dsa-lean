/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.Spacing
import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Counting red runs after projection

Remove waiting and terminal requests and color the head like its
parent. Red jobs in one run have exactly the same blue predecessors.
This definition makes sense even when the head is not unique.
-/

namespace DSA.Hardness.Arity
open Finset

def bucket (B : Finset ℕ) (x : ℕ) := B.filter (· < x)

def score (R B : Finset ℕ) := (R.image (bucket B)).card

variable {R S B C : Finset ℕ} {x y : ℕ}

theorem mem_bucket : y ∈ bucket B x ↔ y ∈ B ∧ y < x := mem_filter

theorem score_le (R B : Finset ℕ) : score R B ≤ R.card := card_image_le

theorem score_red (h : R ⊆ S) (B : Finset ℕ) : score R B ≤ score S B :=
  card_le_card (image_mono _ h)

theorem score_rel (R : Finset ℕ)
    (h : ∀ x ∈ R, ∀ y ∈ R, bucket B x ≠ bucket B y → bucket C x ≠ bucket C y) :
    score R B ≤ score R C := by
  classical
  have pick (i : Finset ℕ) (hi : i ∈ R.image (bucket B)) :
      ∃ x ∈ R, bucket B x = i := mem_image.mp hi
  choose! f hf he using pick
  apply card_le_card_of_injOn (fun i => bucket C (f i))
  · exact fun i hi => mem_image.mpr ⟨_,hf i hi,rfl⟩
  · intro i hi j hj eq
    by_contra ne
    exact h _ (hf i hi) _ (hf j hj)
      (by rw [he i hi,he j hj]; exact ne) eq

end DSA.Hardness.Arity
