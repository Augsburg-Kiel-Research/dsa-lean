/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PropagationReach

@[expose] public section

/-!
# Two extremal paths suffice for each starting position

If a point is missed by every path interval, both ends of the path
lie on the same side of the point. In addition to half-open coverage
we record what happens at right endpoints.
-/
namespace DSA.Project
open Finset
open scoped Classical
noncomputable section

variable {F S A : Finset Seg} {i j r : ℕ} {I J : Seg} {L U : ℚ} {q : ℕ}

def Miss (A : Finset Seg) (x : ℚ) := ∀ K ∈ A, ¬covers K x

theorem Miss.sub {x : ℚ} (h : Miss A x) (hs : S ⊆ A) : Miss S x :=
  fun K hk => h K (hs hk)

theorem side (hi : I.1 < I.2) (ha : arc I J) {x : ℚ}
    (h : ¬covers I x) (g : ¬covers J x) : I.1 ≤ x ↔ J.1 ≤ x := by
  unfold covers at h g
  rcases ha with ⟨hl,hu⟩|⟨hl,hu⟩ <;> constructor <;> intro he
  · exact hl.le.trans he
  · exact hu.le.trans (le_of_not_gt (fun h => g ⟨he,h⟩))
  · exact hl.le.trans (le_of_not_gt (fun hh => h ⟨he,hh⟩))
  · exact hi.le.trans (hu.le.trans (le_of_not_gt (fun h => g ⟨he,h⟩)))

theorem path (h : Valid F L U q) (hi : I ∈ F) (hr : J ∈ ball F {I} r) :
    ∃ T : Finset Seg, T ⊆ F ∧ T.card ≤ r ∧ J ∈ insert I T ∧
      ∀ x, Miss (insert I T) x → (I.1 ≤ x ↔ J.1 ≤ x) := by
  induction r generalizing J with
  | zero =>
    rw [ball,mem_singleton] at hr
    subst J
    exact ⟨∅,empty_subset _,by simp,mem_insert_self _ _,fun _ _ => Iff.rfl⟩
  | succ k ih =>
    rw [ball] at hr
    rcases mem_union.mp hr with hr|hr
    · obtain ⟨T,ht,hc,hj,hp⟩ := ih hr
      exact ⟨T,ht,hc.trans (Nat.le_succ _),hj,hp⟩
    obtain ⟨hj,K,hk,ha⟩ := mem_next.mp hr
    obtain ⟨T,ht,hc,hk',hp⟩ := ih hk
    refine ⟨insert J T,insert_subset hj ht,(card_insert_le _ _).trans (Nat.succ_le_succ hc),
      mem_insert_of_mem (mem_insert_self _ _),?_⟩
    intro x hx
    have hu := hx.sub (insert_subset (mem_insert_self I _) ((subset_insert J T).trans
      (subset_insert I (insert J T))))
    have he := (h.1 K (ball_sub (singleton_subset_iff.mpr hi) _ hk)).2.1
    exact (hp _ hu).trans (side he ha (hu K hk') (hx J (by simp)))

def Protects (A F : Finset Seg) :=
  ∀ x, Miss A x → ∀ J ∈ F, J.1 ≤ x → J.2 ≤ x ∧ (J.2 = x → x ∈ endpoints A)

theorem protects_one (h : Valid F L U q) (hi : I ∈ F) (r : ℕ) :
    ∃ A : Finset Seg, A ⊆ F ∧ I ∈ A ∧ A.card ≤ 2*r+1 ∧ Protects A (ball F {I} r) := by
  have hn : (ball F {I} r).Nonempty := ⟨I,ball_start _ _ _ (mem_singleton_self _)⟩
  obtain ⟨J,hj,hl⟩ := exists_min_image _ Prod.fst hn
  obtain ⟨K,hk,hu⟩ := exists_max_image _ Prod.snd hn
  obtain ⟨T,ht,htc,hjt,hp⟩ := path h hi hj
  obtain ⟨B,hb,hbc,hkb,hq⟩ := path h hi hk
  let W := insert I (T ∪ B)
  have he : insert I T ⊆ W := insert_subset (mem_insert_self _ _)
    (subset_union_left.trans (subset_insert _ _))
  have hf : insert I B ⊆ W := insert_subset (mem_insert_self _ _)
    (subset_union_right.trans (subset_insert _ _))
  refine ⟨W,insert_subset hi (union_subset ht hb),mem_insert_self _ _,
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_union_le _ _).trans (by omega))),?_⟩
  intro x hx M hm hmx
  have hix := (hp x (hx.sub he)).mpr ((hl M hm).trans hmx)
  have hkx := (hq x (hx.sub hf)).mp hix
  have hux : K.2 ≤ x := le_of_not_gt (fun hn => hx K (hf hkb) ⟨hkx,hn⟩)
  exact ⟨(hu _ hm).trans hux,fun h' =>
    (le_antisymm hux (h' ▸ hu M hm)) ▸ right_endpoint (hf hkb)⟩

end
end DSA.Project
