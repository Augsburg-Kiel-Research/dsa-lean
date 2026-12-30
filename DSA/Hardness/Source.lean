/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Numbering
public import DSA.Hardness.Perfect
public import DSA.Hardness.Degrees
public import DSA.Hardness.Cover
public import DSA.Hardness.Soundness
public import DSA.Hardness.Ternary
public import DSA.Hardness.Routing

@[expose] public section

/-!
# From bounded occurrence formulas to numbered triples

Every padding length is allowed so the rectangular constructions can
use the same theorem. The special case uses the least ternary exponent.
The input to this part is the formula after the bounded occurrence
gap reduction. The construction of that formula is a separate step.
-/

namespace DSA.Hardness.Triples
open Finset

variable {M V b m q : ℕ} (p : ℕ) (F : Formula M V)

theorem padded_cover :
    ∃ w : Fin (21*M+p) → ℕ, (∀ i, w i ≤ 2) ∧
      ∀ g x, (∑ i, if values p F g i = x then w i else 0) = 2 := by
  obtain ⟨w, hw, hx, hy, hz⟩ := double_cover F (cycle F)
  let e := index (M := M) p
  refine ⟨fun i => Sum.elim w (fun _ => 2) (e i), ?_, ?_⟩
  · intro i
    change Sum.elim w (fun _ => 2) (e i) ≤ 2
    cases e i with
    | inl r => exact (hw r).trans (by decide)
    | inr j => exact le_rfl
  · intro g x
    unfold values
    split
    · exact extend_cover e (token p) _ w hx x
    split
    · exact extend_cover e (slot p) _ w hy x
    · exact extend_cover e (slot p) _ w hz x

theorem padded_degree (g : Fin 3) (x : Fin (6*M+p)) :
    let a := (univ.filter (fun i => values p F g i = x)).card
    1 ≤ a ∧ a ≤ 6 := by
  constructor
  · obtain ⟨_,_,hc⟩ := padded_cover p F
    obtain ⟨i,hi⟩ := covered_surjective _ (by decide : 0 < 2) hc g x
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  · unfold values
    split
    · exact extend_degree _ _ _ (fun t => (degree_X F t).trans (by decide)) _
    split
    · exact extend_degree _ _ _ degree_Y _
    · exact extend_degree _ _ _ (degree_Z F (cycle F)) _

theorem padded_perfect {a : Fin V → Bool} (ha : F.Satisfies a) :
    ∃ A : Finset (Fin (21*M+p)), (∀ g, Set.InjOn (values p F g) ↑A) ∧ A.card = 6*M+p := by
  obtain ⟨A,hA,hsize⟩ := perfect F (cycle F) a ha
  obtain ⟨B,hB,he⟩ := pad p F hA
  exact ⟨B,hB,he.trans (congrArg (· + p) hsize)⟩

theorem padded_sound (hb : F.Bounded b) (B : Finset (Fin (21*M+p)))
    (h : ∀ g, Set.InjOn (values p F g) ↑B) :
    ∃ a : Fin V → Bool, (F.violated a).card ≤ max 1 (b/2) * (6*M+p - B.card) := by
  obtain ⟨A,hA,hle⟩ := unpad p F h
  obtain ⟨a,ha⟩ := sound F (cycle F) A hA hb
  exact ⟨a,ha.trans (Nat.mul_le_mul_left _ hle)⟩

/-- The properties used by the storage construction, with arbitrary padding. -/
structure Source (b : ℕ) (v W : Fin 3 → Fin m → Fin q) : Prop where
  size : q ≤ m
  degree : ∀ g x, let a := (univ.filter (fun i => v g i = x)).card
                  1 ≤ a ∧ a ≤ 6
  lists : Lists v W
  cover : ∃ w : Fin m → ℕ, (∀ i, w i ≤ 2) ∧ ∀ g x, (∑ i, if v g i = x then w i else 0) = 2
  complete : ∀ a, F.Satisfies a →
    ∃ B : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑B) ∧ B.card = q
  recover : ∀ B : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑B) →
    ∃ a : Fin V → Bool, (F.violated a).card ≤ max 1 (b/2) * (q - B.card)

theorem padded (hb : F.Bounded b) : ∃ W, Source F b (values p F) W := by
  obtain ⟨_,_,hc⟩ := padded_cover p F
  obtain ⟨W,hW⟩ := make_lists _ (covered_surjective _ (by decide : 0 < 2) hc)
  exact ⟨W,by omega,padded_degree p F,hW,padded_cover p F,fun _ => padded_perfect p F,
    padded_sound p F hb⟩

/-- The basic reduction has an exact number of rows and uses the least
admissible exponent. Its coordinate maps are independent of any assignment. -/
theorem source (hM : 0 < M) (hb : F.Bounded b) :
    let ℓ := Nat.clog 3 (2*(21*M)-1)
    let d := (3^ℓ+1)/2 - 21*M
    1 ≤ ℓ ∧ 2*(21*M+d)-1 = 3^ℓ ∧ 21*M+d ≤ 63*M ∧ ∃ W, Source F b (values d F) W := by
  intro ℓ d
  obtain ⟨hℓ,he,hl,hr⟩ := padding hM
  exact ⟨hℓ,by unfold d ℓ; omega,by unfold d ℓ; omega,padded d F hb⟩

namespace Source

variable {F} {v W : Fin 3 → Fin m → Fin q} (s : Source F b v W)
include s

theorem two : Nonempty (Plan v W 2) := by
  obtain ⟨w,hw,hc⟩ := s.cover
  exact plan_of_cover v s.size s.lists w hw hc

theorem one {a : Fin V → Bool} (ha : F.Satisfies a) : Nonempty (Plan v W 1) := by
  obtain ⟨B,hB,he⟩ := s.complete a ha
  exact plan_of_matching v s.size s.lists B hB he

end Source
end DSA.Hardness.Triples
