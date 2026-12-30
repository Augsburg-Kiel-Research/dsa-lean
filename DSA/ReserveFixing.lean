/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

/-!
# Simultaneously fixing independent groups

Each group has a finite uniform domain. An event inspects at most K groups,
and each group affects at most K events. We count completions as integers,
allowing dummy choices at already fixed groups. This avoids all division in
the conditional-expectation argument. The local penalty is the completion
count times K to the number of unspent factors in its budget.
-/

@[expose] public section

namespace DSA.Reserve.Fixing

open Finset Function

variable {G V E : Type*} [DecidableEq G] [Fintype G] [Fintype V] [Fintype E]

/-- Fill the unfixed groups with an independent assignment y. -/
def mix (s : Finset G) (x y : G → V) (g : G) := if g ∈ s then x g else y g

/-- Number of violating completions, with multiplicity at fixed groups. -/
def count (bad : (G → V) → Bool) (s : Finset G) (x : G → V) : ℕ :=
  ∑ y : G → V, if bad (mix s x y) then 1 else 0

def failures (bad : (G → V) → Bool) : ℕ :=
  ∑ y : G → V, if bad y then 1 else 0

/-- Swap an extra independent choice with the entry at g. -/
def exchange (g : G) : V × (G → V) ≃ V × (G → V) where
  toFun p := (p.2 g, update p.2 g p.1)
  invFun p := (p.2 g, update p.2 g p.1)
  left_inv p := by simp
  right_inv p := by simp

/-- Averaging over the possible new values recovers the old count. -/
theorem average (bad : (G → V) → Bool) (s : Finset G) (x : G → V)
    {g : G} (hg : g ∉ s) :
    (∑ v : V, count bad (insert g s) (update x g v)) =
      Fintype.card V * count bad s x := by
  let f := fun p : V × (G → V) => if bad (mix s x p.2) then 1 else (0 : ℕ)
  have he (v : V) (y : G → V) :
      mix (insert g s) (update x g v) y = mix s x (update y g v) := by
    funext j
    by_cases hj : j = g
    · subst j; simp [mix, hg]
    · simp [mix, hj]
  calc
    _ = ∑ p, f (exchange g p) := by
      rw [Fintype.sum_prod_type]
      simp only [count, he, f, exchange, Equiv.coe_fn_mk]
    _ = ∑ p, f p := (exchange g).sum_comp f
    _ = _ := by
      rw [Fintype.sum_prod_type]
      change (∑ _ : V, count bad s x) = _
      rw [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]

/-- The event collection and its declared incidence relation. -/
structure System (G V E : Type*) where
  bad : E → (G → V) → Bool
  scope : E → Finset G
  local_event : ∀ i x y, (∀ g ∈ scope i, x g = y g) → bad i x = bad i y

namespace System

variable (B : System G V E)

def affected (g : G) : Finset E := univ.filter fun i => g ∈ B.scope i

def depth (s : Finset G) (i : E) := (s ∩ B.scope i).card

def penalty (K : ℕ) (s : Finset G) (x : G → V) (i : E) :=
  count (B.bad i) s x * K ^ (K - B.depth s i)

omit [Fintype G] [Fintype V] [Fintype E] in
theorem depth_le (s : Finset G) (i : E) : B.depth s i ≤ (B.scope i).card :=
  card_le_card inter_subset_right

omit [Fintype G] [Fintype V] [Fintype E] in
theorem depth_succ {s : Finset G} {g : G} (hg : g ∉ s) {i : E} (hi : g ∈ B.scope i) :
    B.depth (insert g s) i = B.depth s i + 1 := by
  unfold depth
  have he : insert g s ∩ B.scope i = insert g (s ∩ B.scope i) := by
    ext j
    by_cases hj : j = g
    · subst j; simp [hi]
    · simp [hj]
  rw [he, card_insert_of_notMem (by simp [hg])]

omit [Fintype E] in
theorem unchanged (K : ℕ) (s : Finset G) (x : G → V) (g : G) (v : V)
    {i : E} (hi : g ∉ B.scope i) :
    B.penalty K (insert g s) (update x g v) i = B.penalty K s x i := by
  have he : insert g s ∩ B.scope i = s ∩ B.scope i := by
    ext j
    by_cases hj : j = g
    · subst j; simp [hi]
    · simp [hj]
  unfold penalty depth count
  rw [he]
  congr 1
  apply sum_congr rfl
  intro y _
  have hx : B.bad i (mix (insert g s) (update x g v) y) = B.bad i (mix s x y) := by
    apply B.local_event
    intro j hj
    have hne : j ≠ g := by intro h; apply hi; rwa [← h]
    simp [mix, hne]
  rw [hx]

omit [Fintype E] in
/-- An affected event spends one factor K. The expected new penalty,
multiplied by K, is its old penalty. -/
theorem spent {K : ℕ} (s : Finset G) (x : G → V)
    {g : G} (hg : g ∉ s) {i : E} (hi : g ∈ B.scope i)
    (hk : (B.scope i).card ≤ K) :
    (∑ v : V, B.penalty K (insert g s) (update x g v) i * K) =
      Fintype.card V * B.penalty K s x i := by
  have h := (B.depth_le (insert g s) i).trans hk
  have inc := B.depth_succ hg hi
  have hd : K - B.depth s i = K - B.depth (insert g s) i + 1 := by omega
  unfold penalty
  rw [← sum_mul, ← sum_mul, average _ _ _ hg, hd, pow_succ]
  simp only [Nat.mul_assoc]

/-- Some value keeps the sum of all affected penalties within budget.
This bound does not count events outside the affected set. -/
theorem choose [Nonempty V] {K M : ℕ} (hK : 0 < K)
    (hdeg : ∀ i, (B.scope i).card ≤ K)
    (hdep : ∀ g, (B.affected g).card ≤ K)
    (s : Finset G) (x : G → V) (hx : ∀ i, B.penalty K s x i ≤ M)
    {g : G} (hg : g ∉ s) :
    ∃ v : V, ∀ i, B.penalty K (insert g s) (update x g v) i ≤ M := by
  let f (v : V) := ∑ i ∈ B.affected g, B.penalty K (insert g s) (update x g v) i * K
  have bound : ∑ v, f v ≤ ∑ _ : V, M * K := by
    unfold f
    rw [sum_comm]
    calc
      _ = ∑ i ∈ B.affected g, Fintype.card V * B.penalty K s x i := by
        apply sum_congr rfl
        intro i hi
        exact B.spent s x hg (mem_filter.mp hi).2 (hdeg i)
      _ ≤ Fintype.card V * (M * K) := by
        rw [← mul_sum]
        apply Nat.mul_le_mul_left
        apply (sum_le_sum (s := B.affected g) (fun i _ => hx i)).trans
        rw [sum_const, nsmul_eq_mul, Nat.mul_comm M K]
        exact Nat.mul_le_mul_right M (hdep g)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]
  have opt : ∃ v : V, f v ≤ M * K := by
    by_contra! h
    exact (not_lt.mpr bound) (sum_lt_sum_of_nonempty univ_nonempty fun v _ => h v)
  obtain ⟨v,hv⟩ := opt
  refine ⟨v,fun i => ?_⟩
  by_cases hi : g ∈ B.scope i
  · have hm : i ∈ B.affected g := mem_filter.mpr ⟨mem_univ i, hi⟩
    exact Nat.le_of_mul_le_mul_right
      ((single_le_sum (f := fun j => B.penalty K (insert g s) (update x g v) j * K)
        (fun _ _ => Nat.zero_le _) hm).trans hv) hK
  · rw [B.unchanged K s x g v hi]
    exact hx i

/-- Simultaneous fixing in counting form. Dividing by the number of full
assignments gives the probability condition z K^K < 1. -/
theorem avoid [Nonempty V] {K : ℕ} (hK : 0 < K)
    (hdeg : ∀ i, (B.scope i).card ≤ K)
    (hdep : ∀ g, (B.affected g).card ≤ K)
    (hrare : ∀ i, failures (B.bad i) * K ^ K < Fintype.card (G → V)) :
    ∃ x : G → V, ∀ i, B.bad i x = false := by
  let M := Fintype.card (G → V) - 1
  have all (s : Finset G) : ∃ x : G → V, ∀ i, B.penalty K s x i ≤ M := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨v⟩ := ‹Nonempty V›
      refine ⟨fun _ => v, fun i => ?_⟩
      have h := hrare i
      have he : B.penalty K ∅ (fun _ => v) i = failures (B.bad i) * K^K := by
        have eq (y : G → V) : mix ∅ (fun _ => v) y = y := by funext g; simp [mix]
        simp [penalty, count, eq, depth, failures]
      rw [he]
      unfold M
      omega
    | @insert g s hg ih =>
      obtain ⟨x,hx⟩ := ih
      obtain ⟨v,hv⟩ := B.choose hK hdeg hdep s x hx hg
      exact ⟨_,hv⟩
  obtain ⟨x,hx⟩ := all univ
  refine ⟨x,fun i => ?_⟩
  cases hbad : B.bad i x with
  | false => rfl
  | true =>
    have hcount : count (B.bad i) univ x = Fintype.card (G → V) := by
      have eq (y : G → V) : mix univ x y = x := by funext g; simp [mix]
      simp [count, eq, hbad]
    have pe := hx i
    unfold penalty at pe
    rw [hcount] at pe
    have h₁ := Nat.le_mul_of_pos_right (Fintype.card (G → V))
      (Nat.pow_pos (n := K - B.depth univ i) hK)
    have h₂ : 0 < Fintype.card (G → V) := Fintype.card_pos
    unfold M at pe
    omega

end System

end DSA.Reserve.Fixing
