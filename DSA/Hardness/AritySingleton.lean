/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityScore
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# Singletons in the two projected colors

For any set of runs, each run contributes at least two when a
singleton is counted twice. To compare the two colors, encode each
red run by the red predecessors of its last blue predecessor. A
nonempty code always represents a blue run with red neighbors on
both sides.
-/

namespace DSA.Hardness.Arity
open Finset

variable {R B : Finset ℕ} {x : ℕ}

def solo (R B : Finset ℕ) :=
  R.filter (fun x => ∀ y ∈ R, bucket B y = bucket B x → y = x)

def innerSolo (B R : Finset ℕ) :=
  (solo B R).filter (fun x => (∃ y ∈ R, y < x) ∧ (∃ y ∈ R, x < y))

theorem mem_solo : x ∈ solo R B ↔
    x ∈ R ∧ ∀ y ∈ R, bucket B y = bucket B x → y = x :=
  mem_filter

theorem mem_innerSolo : x ∈ innerSolo B R ↔
    x ∈ solo B R ∧ (∃ y ∈ R, y < x) ∧ (∃ y ∈ R, x < y) :=
  mem_filter

private theorem run_count (R B : Finset ℕ) {T : Finset (Finset ℕ)}
    (ht : T ⊆ R.image (bucket B)) :
    2*T.card ≤ R.card + ((solo R B).filter (fun x => bucket B x ∈ T)).card := by
  calc
    _ = ∑ _ ∈ T, (2:ℕ) := by simp [mul_comm]
    _ ≤ ∑ t ∈ T, ((R.filter (fun x => bucket B x = t)).card +
        ((solo R B).filter (fun x => bucket B x = t)).card) := by
      refine sum_le_sum ?_
      intro t h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (ht h)
      let E := R.filter (fun y => bucket B y = bucket B x)
      have ex : x ∈ E := mem_filter.mpr ⟨hx,rfl⟩
      by_cases he : 2 ≤ E.card
      · exact he.trans (Nat.le_add_right _ _)
      have pos : 0 < E.card := card_pos.mpr ⟨x,ex⟩
      obtain ⟨y,ey⟩ := card_eq_one.mp (show E.card = 1 by omega)
      have hs : x ∈ solo R B := by
        refine mem_solo.mpr ⟨hx,fun z hz e => ?_⟩
        have ez : z ∈ E := mem_filter.mpr ⟨hz,e⟩
        rw [ey,mem_singleton] at ex ez
        exact ez.trans ex.symm
      have pos' : 0 < ((solo R B).filter (fun y => bucket B y = bucket B x)).card :=
        card_pos.mpr ⟨x,mem_filter.mpr ⟨hs,rfl⟩⟩
      exact Nat.add_le_add pos pos'
    _ ≤ _ := by
      rw [sum_add_distrib,sum_card_fiberwise_eq_card_filter,sum_card_fiberwise_eq_card_filter]
      exact Nat.add_le_add_right (card_filter_le _ _) _

theorem solo_count (R B : Finset ℕ) : 2*score R B ≤ R.card + (solo R B).card :=
  (run_count R B (T := R.image (bucket B)) (by exact fun _ h => h)).trans
    (Nat.add_le_add_left (card_filter_le _ _) _)

private def interior (B R : Finset ℕ) :=
  B.filter (fun x => (∃ y ∈ R, y < x) ∧ (∃ y ∈ R, x < y))

private def code (R t : Finset ℕ) :=
  if h : t.Nonempty then bucket R (t.max' h) else ∅

private theorem code_mem {t : Finset ℕ} (ht : t ∈ R.image (bucket B)) :
    code R t ∈ insert ∅ ((interior B R).image (bucket R)) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  unfold code
  split
  · next h =>
    let y := (bucket B x).max' h
    have hy : y ∈ B ∧ y < x := mem_bucket.mp (max'_mem _ _)
    by_cases hn : (bucket R y).Nonempty
    · obtain ⟨z,hz⟩ := hn
      have hz' := mem_bucket.mp hz
      have : y ∈ interior B R := mem_filter.mpr
        ⟨hy.1,⟨z,hz'.1,hz'.2⟩,⟨x,hx,hy.2⟩⟩
      exact mem_insert_of_mem (mem_image_of_mem _ this)
    · exact mem_insert.mpr (.inl (not_nonempty_iff_eq_empty.mp hn))
  · exact mem_insert_self _ _

private theorem code_sub {x y : ℕ} (hd : Disjoint R B) (hx : x ∈ R)
    (e : code R (bucket B x) = code R (bucket B y)) :
    bucket B y ⊆ bucket B x := by
  intro z hz
  have hz' := (mem_bucket.mp hz).1
  refine mem_bucket.mpr ⟨hz',?_⟩
  have hne : x ≠ z := by rintro rfl; exact disjoint_left.mp hd hx hz'
  by_contra! h
  have ht : (bucket B y).Nonempty := ⟨z,hz⟩
  have mem : x ∈ code R (bucket B y) := by
    rw [code,dite_eq_left ht]
    exact mem_bucket.mpr ⟨hx,(lt_of_le_of_ne h hne).trans_le (le_max' _ _ hz)⟩
  rw [← e,code] at mem
  split at mem
  · next h =>
    have lt := (mem_bucket.mp (max'_mem (bucket B x) h)).2
    exact (lt_asymm lt) (mem_bucket.mp mem).2
  · exact notMem_empty _ mem

private theorem interior_count (hd : Disjoint R B) :
    score R B ≤ ((interior B R).image (bucket R)).card + 1 := by
  apply le_trans _ (card_insert_le ∅ _)
  apply card_le_card_of_injOn (code R)
  · exact fun _ ht => code_mem ht
  · intro s hs t ht he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    exact Subset.antisymm (code_sub hd hy he.symm) (code_sub hd hx he)

/-- Blue jobs must also have red neighbors on both sides. The initial
red run may have no earlier blue run, accounting for the extra two. -/
theorem innerSolo_count (hd : Disjoint R B) :
    2*score R B ≤ B.card + (innerSolo B R).card + 2 := by
  let T := (interior B R).image (bucket R)
  have incl : T ⊆ B.image (bucket R) := image_mono _ (filter_subset _ _)
  have sub : (solo B R).filter (fun x => bucket R x ∈ T) ⊆ innerSolo B R := by
    intro x hx
    obtain ⟨hs,ht⟩ := mem_filter.mp hx
    obtain ⟨y,hy,e⟩ := mem_image.mp ht
    obtain ⟨hb,hmid⟩ := mem_filter.mp hy
    obtain rfl := (mem_solo.mp hs).2 _ hb e
    exact mem_innerSolo.mpr ⟨hs,hmid⟩
  have h : 2*T.card ≤ B.card + (innerSolo B R).card :=
    (run_count B R incl).trans (Nat.add_le_add_left (card_le_card sub) _)
  have h' : score R B ≤ T.card + 1 := interior_count hd
  omega

end DSA.Hardness.Arity
