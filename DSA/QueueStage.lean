/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueVariation

@[expose] public section

/-!
# Grouping requests into cohorts

P = (p,M) gives the depth and the upper bound on the number of active
requests of this height. The same pass processes all disjoint components
of a level. Two retained requests in one cohort overlap at the later
start. Cohorts with the same residue code cannot overlap each other.
-/

namespace DSA.Queue.Layer
open Machine.Boxing Finset

abbrev Plan := ℕ × ℕ
def r (P : Plan) := P.2 / P.1
def b (P : Plan) := r P / P.1 + 1
def bands (P : Plan) := 4 * P.1 + 1
def blocks (P : Plan) := 3 * bands P
def denom (P : Plan) := (P.1*P.1) * blocks P
def quota (P : Plan) := P.2 / denom P

def selection (P : Plan) (xs : Chain) := marks xs (r P) (xs.map start)
def lengthy (P : Plan) (xs : Chain) := long (selection P xs) xs
def clocks (P : Plan) (xs : Chain) := events (lengthy P xs)
def cell (P : Plan) (xs : Chain) := init (selection P xs) (clocks P xs) (b P)
def next (P : Plan) (xs : Chain) := remain (selection P xs) (clocks P xs) (b P) xs
def short (P : Plan) (xs : Chain) := retained (selection P xs) (clocks P xs) (b P) xs
def group (P : Plan) (xs : Chain) (z : ℕ × ℕ) :=
  (short P xs).filter fun i => decide (cell P xs i = z)
def block (P : Plan) (z : ℕ × ℕ) := z.1 % 3 * bands P + z.2 % bands P

variable {P : Plan} {xs : Chain} {i j : Item} {z : ℕ × ℕ} {N : ℕ}

theorem denom_pos (hp : 0 < P.1) : 0 < denom P := by unfold denom blocks bands; positivity
theorem bands_pos (P : Plan) : 0 < bands P := Nat.succ_pos _
theorem b_pos (P : Plan) : 0 < b P := Nat.succ_pos _
theorem b_scale (hp : 0 < P.1) : r P < P.1 * b P := Nat.lt_mul_div_succ _ hp

theorem block_lt (P : Plan) (z : ℕ × ℕ) : block P z < blocks P := by
  have hh : z.1 % 3 ≤ 2 := by omega
  have hl := Nat.mul_le_mul_right (bands P) hh
  have hv := Nat.mod_lt z.2 (bands_pos P)
  unfold block blocks
  omega

theorem selection_spec (P : Plan) (xs : Chain) :
    Marked xs (r P) (xs.map start) (selection P xs) := marked _ _ _

theorem lengthy_cap (P : Plan) (xs : Chain) : Cap (lengthy P xs) (2*r P) :=
  long_cap (selection_spec P xs)

theorem depth (P : Plan) (hx : xs.Nodup) (h : Cap xs N) :
    Cap (next P xs) (N-(r P+1)) :=
  cap_next (selection_spec P xs) hx (fun _ hi => List.mem_map_of_mem hi) h

theorem stages (P : Plan) (hi : i ∈ xs) :
    i ∈ lengthy P xs ∨ i ∈ short P xs ∨ i ∈ next P xs := by
  by_cases hl : 3 ≤ (hits (selection P xs) i).length
  · exact Or.inl (mem_long.mpr ⟨hi,hl⟩)
  by_cases he : cell P xs i = fin (selection P xs) (clocks P xs) (b P) i
  · exact Or.inr (Or.inr (mem_remain.mpr ⟨hi,he⟩))
  exact Or.inr (Or.inl (mem_retained.mpr ⟨hi,he,lt_of_not_ge hl⟩))

theorem short_not_next (hi : i ∈ short P xs) : i ∉ next P xs :=
  fun hj => (mem_retained.mp hi).2.1 (mem_remain.mp hj).2

theorem short_not_long (hi : i ∈ short P xs) : i ∉ lengthy P xs :=
  fun hj => (mem_retained.mp hi).2.2.not_ge (mem_long.mp hj).2

theorem next_sub (P : Plan) (xs : Chain) : (next P xs).Sublist xs := List.filter_sublist
theorem lengthy_sub (P : Plan) (xs : Chain) : (lengthy P xs).Sublist xs := List.filter_sublist
theorem short_sub (P : Plan) (xs : Chain) : (short P xs).Sublist xs := List.filter_sublist

@[simp] theorem mem_group : i ∈ group P xs z ↔ i ∈ short P xs ∧ cell P xs i = z := by
  simp [group]

theorem group_sub (P : Plan) (xs : Chain) (z : ℕ × ℕ) : (group P xs z).Sublist xs :=
  List.filter_sublist.trans (short_sub _ _)

theorem group_size (hs : Sound xs) (hx : xs.Nodup) (h : Cap xs N) (P : Plan) (z : ℕ × ℕ) :
    (group P xs z).length ≤ N := by
  let G := group P xs z
  rw [← List.toFinset_card_of_nodup (hx.sublist (group_sub P xs z))]
  by_cases he : G.toFinset.Nonempty
  · obtain ⟨j,hj,hmax⟩ := exists_max_image _ start he
    have hg := mem_group.mp (List.mem_toFinset.mp hj)
    apply le_trans _ (h (start j))
    apply card_le_card
    intro i hi
    have hd := mem_group.mp (List.mem_toFinset.mp hi)
    exact mem_live.mpr ⟨(short_sub _ _).subset hd.1,hmax i hi,
      cohort_common hd.1 hs (hd.2.trans hg.2.symm)⟩
  · change G.toFinset.card ≤ N
    simp [not_nonempty_iff_eq_empty.mp he]

theorem mod_unique {a c w : ℕ} (h : a ≤ c) (h' : c < a+w) (he : a%w = c%w) :
    a = c := by
  have hs := Nat.div_add_mod a w
  have ht := Nat.div_add_mod c w
  rw [he] at hs
  by_cases hd : a / w < c / w
  · have hh := Nat.mul_le_mul_left w (show a / w + 1 ≤ c / w from hd)
    rw [mul_add,mul_one] at hh
    omega
  · have hh := Nat.mul_le_mul_left w (le_of_not_gt hd)
    omega

theorem split_code {a c u v w : ℕ} (hu : u < w) (hv : v < w)
    (he : a*w+u = c*w+v) : a = c ∧ u = v := by
  rcases lt_trichotomy a c with h | h | h
  · have hh := Nat.mul_le_mul_right w (show a+1 ≤ c from h)
    rw [add_mul,one_mul] at hh
    omega
  · subst c
    exact ⟨rfl,Nat.add_left_cancel he⟩
  · have hh := Nat.mul_le_mul_right w (show c+1 ≤ a from h)
    rw [add_mul,one_mul] at hh
    omega

theorem block_eq {x y : ℕ × ℕ} (he : block P x = block P y) :
    x.1%3 = y.1%3 ∧ x.2%bands P = y.2%bands P :=
  split_code (Nat.mod_lt _ (bands_pos P)) (Nat.mod_lt _ (bands_pos P)) he

theorem div_gap {a c d u : ℕ} (hd : 0 < d) (hg : c ≤ a + u*d) : c / d ≤ a / d + u := by
  have h₂ := Nat.lt_mul_div_succ a hd
  rw [mul_add,mul_one,mul_comm d] at h₂
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hd).mpr
  rw [Nat.succ_eq_add_one,add_mul,one_mul,add_mul]
  omega

theorem shared_block_le (hp : 0 < P.1) (hx : xs.Nodup) (hs : Sound xs)
    (hi : i ∈ short P xs) (ht : Touch i j) (hl : start i ≤ start j)
    (hk : block P (cell P xs i) = block P (cell P xs j)) :
    cell P xs i = cell P xs j := by
  obtain ⟨ha,hb⟩ := block_eq hk
  let m := selection P xs
  have he : prior m (start i) = prior m (start j) := by
    refine mod_unique (prior_mono _ hl) ?_ ha
    have h₁ := prior_hits m (hs _ (mem_retained.mp hi).1)
    have h₂ : (hits m i).length < 3 := (mem_retained.mp hi).2.2
    have h₃ := prior_mono m ht.2.le
    omega
  refine Prod.ext he (mod_unique (Nat.div_le_div_right (passed_mono (clocks P xs) hl)) ?_ hb)
  have hc := unit_variation (selection_spec P xs) hx hl he
  have hy : 4 * r P ≤ 4 * P.1 * b P := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (b_scale hp).le
  have hu := div_gap (b_pos P) (hc.trans (Nat.add_le_add_left hy _))
  exact Nat.lt_succ_of_le hu

theorem shared_block (hp : 0 < P.1) (hx : xs.Nodup) (hs : Sound xs)
    (hi : i ∈ short P xs) (hj : j ∈ short P xs) (ht : Touch i j)
    (hk : block P (cell P xs i) = block P (cell P xs j)) :
    cell P xs i = cell P xs j := by
  rcases le_total (start i) (start j) with hl | hl
  · exact shared_block_le hp hx hs hi ht hl hk
  exact (shared_block_le hp hx hs hj ht.symm hl hk.symm).symm

end DSA.Queue.Layer
