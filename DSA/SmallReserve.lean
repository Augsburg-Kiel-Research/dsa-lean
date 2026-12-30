/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallLedger

@[expose] public section

/-!
# An integral vacancy reserve per level

Reserve 4bs places for each endpoint order whenever enough vacancies
are available. An active new box then certifies that at least 4bs old
vacancies are occupied. This fixed threshold avoids rounding A/2.
-/
namespace DSA.Box.Fine

variable {ι : Type} {b s k : ℕ} {xs : List ι}

def allowance (b s : ℕ) := 4 * (b*s)

def save (k : ℕ) (A B : Order ι) (xs : List ι) :=
  let ys := A.sort xs
  ys.take k ++ (B.sort (ys.drop k)).take k

def tail (k : ℕ) (A B : Order ι) (xs : List ι) :=
  (B.sort ((A.sort xs).drop k)).drop k

def batchesOf (b s k : ℕ) (A B : Order ι) (xs : List ι) :=
  let ys := tail k A B xs
  strips b s ys.length A B ys

theorem batch_perm (hb : 0 < b) (hs : 0 < s) (k : ℕ) (A B : Order ι) (xs : List ι) :
    (batchesOf b s k A B xs).flatten.Perm (tail k A B xs) :=
  strips_perm A B (strips_fuel hb hs _)

theorem save_perm (k : ℕ) (A B : Order ι) (xs : List ι) :
    (save k A B xs ++ tail k A B xs).Perm xs := by
  simp only [save,tail,List.append_assoc,List.take_append_drop]
  apply ((List.Perm.refl _).append (B.perm _)).trans
  rw [List.take_append_drop]
  exact A.perm xs

theorem save_len (k : ℕ) (A B : Order ι) (xs : List ι) :
    (save k A B xs).length ≤ 2*k := by
  simp only [save,List.length_append,List.length_take]
  omega

theorem save_active (k : ℕ) {A B : Order ι} {p : ι → Bool} (hp : A.initial p ∨ B.initial p)
    (ht : 0 < units p (tail k A B xs)) : k ≤ units p (save k A B xs) := by
  unfold save
  dsimp only
  rw [units_append]
  rcases hp with ha | hb
  · have hs : 0 < units p ((A.sort xs).drop k) := by
      have h := units_split p k (B.sort ((A.sort xs).drop k))
      rw [units_perm p (B.perm _)] at h
      unfold tail at ht
      omega
    exact (front_take (ha xs) hs).symm.le.trans (Nat.le_add_right _ _)
  · exact (front_take (hb _) ht).symm.le.trans (Nat.le_add_left _ _)

theorem strip_extra (hb : 0 < b) (hs : 0 < s) {A B : Order ι} {p : ι → Bool}
    (hp : A.initial p ∨ B.initial p) (h : xs.length ≤ 2*(b*s*s)) :
    rows b p (strips b s xs.length A B xs) ≤ units p xs + allowance b s := by
  have ha := strips_rows A B p (strips_fuel hb hs xs)
  have he : s * rows b p (strips b s xs.length A B xs) ≤
      (s+1) * units p xs + s * (b*s) + s*b :=
    hp.elim (fun h => (ha.1 h).trans (Nat.le_add_right _ _)) ha.2
  have hu : units p xs ≤ 2*(b*s*s) := (List.length_filter_le _ _).trans h
  have ht := Nat.mul_le_mul_left (s*b) (show 1 ≤ s by omega)
  apply Nat.le_of_mul_le_mul_left _ hs
  unfold allowance
  nlinarith

theorem charge_batch (hb : 0 < b) (hs : 0 < s) (k : ℕ) {A B : Order ι} {p : ι → Bool}
    (hp : A.initial p ∨ B.initial p) (h : xs.length ≤ 2*(b*s*s)) :
    rows b p (batchesOf b s k A B xs) ≤ units p xs + (allowance b s - k) := by
  have hh := units_perm p (save_perm k A B xs)
  rw [units_append] at hh
  have hlen := (save_perm k A B xs).length_eq
  rw [List.length_append] at hlen
  by_cases ht : 0 < units p (tail k A B xs)
  · have ha := save_active k hp ht
    have hc := strip_extra hb hs hp (xs := tail k A B xs) (by omega)
    unfold batchesOf
    dsimp only
    omega
  · have he : units p (batchesOf b s k A B xs).flatten = 0 := by
      rw [units_perm p (batch_perm hb hs _ _ _ _)]
      omega
    rw [rows_zero b he]
    omega

variable {X : Instance ι}

theorem charge_active (hb : 0 < b) (hs : 0 < s) (k : ℕ) {m : ℚ}
    (hm : ∀ i ∈ xs, X.Active i m) (h : xs.length ≤ 2*(b*s*s)) (t : ℚ) :
    rows b (active X t) (batchesOf b s k (byStart X) (byStop X) xs) ≤
    units (active X t) xs + (allowance b s - k) := by
  obtain ⟨p,hp,he⟩ := initial_query X hm t
  have hh := charge_batch hb hs k hp h
  have hx : units p xs = units (active X t) xs := congrArg List.length (List.filter_congr he)
  rw [hx] at hh
  apply le_trans _ hh
  apply le_of_eq
  unfold rows units
  congr 2
  apply List.filter_congr
  intro l hl
  have hm' (i : ι) (hi : i ∈ l) : i ∈ xs :=
    (save_perm _ _ _ _).mem_iff.mp (List.mem_append_right _
      ((batch_perm hb hs _ _ _ _).mem_iff.mp (List.mem_flatten.mpr ⟨l,hl,hi⟩)))
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact exists_congr fun i => and_congr_right fun hi => by rw [he i (hm' i hi)]

end DSA.Box.Fine
