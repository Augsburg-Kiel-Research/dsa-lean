/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchSequence

@[expose] public section

/-!
# Stack each block in its original queue order
-/
namespace DSA.Batch.Sequence

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {p : Params} (L : Sequence X p)

def number (i : ι) (hi : i ∈ L.xs) : Fin L.pieces.n :=
  ⟨L.xs.idxOf i,List.idxOf_lt_length_iff.mpr hi⟩

def owner (i : ι) (hi : i ∈ L.xs) := L.pieces.owner (L.number i hi)

def level (i : ι) (hi : i ∈ L.xs) := (L.pieces.offset (L.number i hi)).val

def bottom (i : ι) (hi : i ∈ L.xs) := (L.level i hi:ℚ)*L.h

theorem member (i : ι) (hi : i ∈ L.xs) : i ∈ L.members (L.owner i hi) := by
  apply (L.mem _ _).mpr
  refine ⟨L.pieces.offset (L.number i hi),?_⟩
  exact (congrArg L.item (L.pieces.restore (L.number i hi))).trans (List.idxOf_get (List.idxOf_lt_length_iff.mpr hi))

theorem present (i : ι) (hi : i ∈ L.xs) (t : ℚ) (ht : X.Active i t) :
    L.hull.Active (L.owner i hi) t := by
  obtain ⟨hl,hr⟩ := L.hulls.overlap _ _ (L.member i hi)
  exact ⟨hl.trans ht.1,ht.2.trans_le hr⟩

theorem step (i : ι) (hi : i ∈ L.xs) :
    L.bottom i hi + X.height i = ((L.level i hi+1:ℕ):ℚ)*L.h := by
  rw [bottom,L.heights i hi,Nat.cast_succ,add_mul,one_mul]

theorem fits (i : ι) (hi : i ∈ L.xs) : 0 ≤ L.bottom i hi ∧ L.bottom i hi+X.height i ≤ p.V := by
  have hh : L.level i hi < L.pieces.b :=
    (L.pieces.offset (L.number i hi)).isLt.trans_le (min_le_left _ _)
  rw [L.step]
  exact ⟨mul_nonneg (Nat.cast_nonneg _) L.h_range.1.le,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) L.h_range.1.le).trans L.weight.2⟩

theorem levels (i j : ι) (hi : i ∈ L.xs) (hj : j ∈ L.xs)
    (hn : i ≠ j) (he : L.owner i hi = L.owner j hj) : L.level i hi ≠ L.level j hj := by
  intro hl
  have he' := congrArg Fin.val he
  have hr (k : ι) (hk : k ∈ L.xs) :
      (L.owner k hk).val*L.pieces.b+L.level k hk = (L.number k hk).val :=
    congrArg Fin.val (L.pieces.restore (L.number k hk))
  have hn' : L.number i hi = L.number j hj := by
    apply Fin.ext
    rw [← hr,← hr j,he',hl]
  apply hn
  calc
    i = L.item (L.number i hi) := (List.idxOf_get (List.idxOf_lt_length_iff.mpr hi)).symm
    _ = L.item (L.number j hj) := congrArg L.item hn'
    _ = j := List.idxOf_get (List.idxOf_lt_length_iff.mpr hj)

theorem separate (i j : ι) (hi : i ∈ L.xs) (hj : j ∈ L.xs)
    (hn : i ≠ j) (he : L.owner i hi = L.owner j hj) :
    L.bottom i hi+X.height i ≤ L.bottom j hj ∨ L.bottom j hj+X.height j ≤ L.bottom i hi := by
  rw [L.step i,L.step j]
  exact (lt_or_gt_of_ne (L.levels i j hi hj hn he)).imp
    (fun h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) L.h_range.1.le)
    (fun h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) L.h_range.1.le)

end DSA.Batch.Sequence
