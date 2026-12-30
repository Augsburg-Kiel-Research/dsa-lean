/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Monotone.Basic

@[expose] public section

namespace DSA.Hardness.Ranks

/-!
# Comparing moving ranks

A comparison at checkpoint `c j` reads bit `L - (j + 1)`, starting with
the most significant bit. The two ranks may change even during the test.
In the reverse pass the checkpoints are indexed backwards in time.
-/

/-- Bit zero is the least significant bit. -/
def digit (x i : ℕ) : ℕ := x / 2^i % 2

theorem append_digit (x i : ℕ) : x / 2^i = 2 * (x / 2^(i+1)) + digit x i := by
  rw [digit, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  omega

variable {T : Type*} [Preorder T] {L : ℕ} {x y : T → ℕ} {c : ℕ → T}

/-- The order on the high bits already checked persists to any checkpoint
following all of their comparisons. -/
theorem prefix_le (hx : Monotone x) (hy : Antitone y)
    (hyL : ∀ t, y t < 2 ^ L)
    (hc : ∀ i j, i < j → j < L → c i ≤ c j)
    (hd : ∀ j < L, digit (y (c j)) (L - (j+1)) ≤ digit (x (c j)) (L - (j+1)))
    {k : ℕ} (hk : k ≤ L) {t : T} (ht : ∀ j < k, c j ≤ t) :
    y t / 2^(L-k) ≤ x t / 2^(L-k) := by
  induction k generalizing t with
  | zero =>
    rw [Nat.sub_zero, Nat.div_eq_of_lt (hyL t)]
    exact Nat.zero_le _
  | succ k ih =>
    have hpre := ih (by omega) (t := c k) (fun j hj => hc j k hj hk)
    rw [show L - k = L - (k+1) + 1 by omega] at hpre
    have hbit := hd k hk
    have hnow : y (c k) / 2^(L-(k+1)) ≤ x (c k) / 2^(L-(k+1)) := by
      rw [append_digit (y (c k)), append_digit (x (c k))]
      omega
    have htime := ht k (Nat.lt_succ_self _)
    exact (Nat.div_le_div_right (hy htime)).trans
      (hnow.trans (Nat.div_le_div_right (hx htime)))

/-- A left-to-right pass establishes the rank order without assuming that
either rank is fixed at the comparisons. -/
theorem from_left (hx : Monotone x) (hy : Antitone y)
    (hyL : ∀ t, y t < 2 ^ L)
    (hc : ∀ i j, i < j → j < L → c i ≤ c j)
    (hd : ∀ j < L, digit (y (c j)) (L - (j+1)) ≤ digit (x (c j)) (L - (j+1)))
    {t : T} (ht : ∀ j < L, c j ≤ t) : y t ≤ x t := by
  simpa using prefix_le hx hy hyL hc hd le_rfl ht

/-- Reading the last pass from the right reverses both the rank order
and the order of the checkpoints. -/
theorem from_right (hx : Monotone x) (hy : Antitone y)
    (hxL : ∀ t, x t < 2 ^ L)
    (hc : ∀ i j, i < j → j < L → c j ≤ c i)
    (hd : ∀ j < L, digit (x (c j)) (L - (j+1)) ≤ digit (y (c j)) (L - (j+1)))
    {t : T} (ht : ∀ j < L, t ≤ c j) : x t ≤ y t :=
  from_left (T := Tᵒᵈ) (c := c) (x := y) (y := x)
    hy.dual_left hx.dual_left hxL hc hd (t := t) ht

/-- Equality in the middle. Given any ordered pair of checkpoints between
the two passes, all four readings give the same rank. -/
theorem lock (hx : Monotone x) (hy : Antitone y)
    (hxL : ∀ t, x t < 2 ^ L) (hyL : ∀ t, y t < 2 ^ L)
    {left right : ℕ → T}
    (hl : ∀ i j, i < j → j < L → left i ≤ left j)
    (hr : ∀ i j, i < j → j < L → right j ≤ right i)
    (hdl : ∀ j < L, digit (y (left j)) (L - (j+1)) ≤ digit (x (left j)) (L - (j+1)))
    (hdr : ∀ j < L, digit (x (right j)) (L - (j+1)) ≤ digit (y (right j)) (L - (j+1)))
    {s t : T} (hs : ∀ j < L, left j ≤ s) (hst : s ≤ t) (ht : ∀ j < L, t ≤ right j) :
    y s = x s ∧ x s = x t ∧ x t = y t := by
  have h₁ := from_left hx hy hyL hl hdl hs
  have h₂ := from_right hx hy hxL hr hdr ht
  have h₃ := hx hst
  have h₄ := hy hst
  omega

/-- Once both ranks are locked, the two coordinate comparisons can be
combined even though they are performed at different times. -/
theorem coordinate_eq {a b : ℕ} (ha : a < 2 ^ L) (hb : b < 2 ^ L)
    (hab : ∀ j < L, digit a (L - (j+1)) ≤ digit b (L - (j+1)))
    (hba : ∀ j < L, digit b (L - (j+1)) ≤ digit a (L - (j+1))) : a = b := by
  exact le_antisymm
    (from_left (x := fun _ : ℕ => b) (y := fun _ => a) (c := id) (t := L)
      monotone_const antitone_const (fun _ => ha) (fun _ _ h _ => h.le) hab (fun _ h => h.le))
    (from_left (x := fun _ : ℕ => a) (y := fun _ => b) (c := id) (t := L)
      monotone_const antitone_const (fun _ => hb) (fun _ _ h _ => h.le) hba (fun _ h => h.le))

/-- A class-zero position is the distinguished copy of a coordinate. -/
def classCode (q i : ℕ) : ℕ := if i < q then 0 else 1

theorem monotone_classCode (q : ℕ) : Monotone (classCode q) := by
  intro i j hij
  unfold classCode
  split <;> split <;> omega

/-- Agreement of the two opposite classes at the middle of each test
makes selection permanent across all three coordinates. -/
theorem selection {q : ℕ} {s : Fin 3 → ℕ}
    (hplus : Monotone (classCode q ∘ s)) (hminus : Antitone (classCode q ∘ s))
    (g : Fin 3) : s g < q ↔ s 0 < q := by
  have h : classCode q (s 0) = classCode q (s g) :=
    le_antisymm (hplus (Fin.zero_le g)) (hminus (Fin.zero_le g))
  unfold classCode at h
  split at h <;> split at h <;> omega

variable {m q : ℕ} {R : Type*} [Fintype R]

/-- At most `m - q` regular rooms can hold nondistinguished positions. -/
theorem count_unselected {s : R → Fin m} (hs : Function.Injective s) :
    (Finset.univ.filter (fun r => ¬(s r).val < q)).card ≤ m - q := by
  let A := Finset.univ.filter (fun r => ¬(s r).val < q)
  have he (r : A) : ¬ (s r.val).val < q := (Finset.mem_filter.mp r.property).2
  let f : A → Fin (m-q) := fun r => ⟨(s r.val).val - q, by have := he r; omega⟩
  have hi : Function.Injective f := by
    intro r r' h
    have hh := congrArg Fin.val h
    change (s r.val).val - q = (s r'.val).val - q at hh
    have := he r
    have := he r'
    apply Subtype.ext
    apply hs
    apply Fin.ext
    omega
  have h := Fintype.card_le_of_injective f hi
  rwa [Fintype.card_coe, Fintype.card_fin] at h

/-- `v g i` is the value of coordinate `g` in triple `i`. The output is a
set of triple indices on which every coordinate is injective. -/
theorem extract {v w : Fin 3 → Fin m → Fin q}
    {i : R → Fin m} {s : Fin 3 → R → Fin m}
    (hq : q ≤ m) (hi : Function.Injective i) (hs : ∀ g, Function.Injective (s g))
    (hw : ∀ g p, p.val < q → (w g p).val = p.val)
    (hval : ∀ g r, v g (i r) = w g (s g r))
    (hsel : ∀ g r, (s g r).val < q ↔ (s 0 r).val < q) :
    Fintype.card R ≤ m ∧ ∃ M : Finset (Fin m),
      (∀ g, Set.InjOn (v g) ↑M) ∧ q - (m - Fintype.card R) ≤ M.card := by
  let A := Finset.univ.filter (fun r => (s 0 r).val < q)
  have hG := Fintype.card_le_of_injective i hi
  rw [Fintype.card_fin] at hG
  refine ⟨hG, A.image i, ?_, ?_⟩
  · intro g a ha b hb he
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    have hv (r : R) (hr : r ∈ A) : (v g (i r)).val = (s g r).val := by
      rw [hval]
      exact hw g _ ((hsel g r).mpr (Finset.mem_filter.mp hr).2)
    apply congrArg i
    apply hs g
    apply Fin.ext
    rw [← hv r hr, ← hv t ht, he]
  · rw [Finset.card_image_of_injective _ hi]
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun r => (s 0 r).val < q)
    rw [Finset.card_univ] at h
    have hn := count_unselected (q := q) (hs 0)
    unfold A
    omega

/-- Matching extraction directly from the bit tests on the locked ranks.
The two class monotonicity hypotheses concern coordinate changes only.
The coordinate positions themselves can be reordered within their class. -/
theorem extract_of_tests {v w : Fin 3 → Fin m → Fin q}
    {i : R → Fin m} {s : Fin 3 → R → Fin m}
    (hq : q ≤ m) (hL : m ≤ 2 ^ L)
    (hi : Function.Injective i) (hs : ∀ g, Function.Injective (s g))
    (hw : ∀ g p, p.val < q → (w g p).val = p.val)
    (hvw : ∀ g r j, j < L →
      digit (v g (i r)).val (L - (j+1)) ≤ digit (w g (s g r)).val (L - (j+1)))
    (hwv : ∀ g r j, j < L →
      digit (w g (s g r)).val (L - (j+1)) ≤ digit (v g (i r)).val (L - (j+1)))
    (hplus : ∀ r, Monotone (fun g => classCode q (s g r).val))
    (hminus : ∀ r, Antitone (fun g => classCode q (s g r).val)) :
    Fintype.card R ≤ m ∧ ∃ M : Finset (Fin m),
      (∀ g, Set.InjOn (v g) ↑M) ∧ q - (m - Fintype.card R) ≤ M.card := by
  refine extract (v := v) (w := w) hq hi hs hw ?_ ?_
  · intro g r
    have hbound (a : Fin q) := a.isLt.trans_le (hq.trans hL)
    exact Fin.ext (coordinate_eq (hbound _) (hbound _) (hvw g r) (hwv g r))
  · intro g r
    exact selection (s := fun k => (s k r).val) (hplus r) (hminus r) g

end DSA.Hardness.Ranks
