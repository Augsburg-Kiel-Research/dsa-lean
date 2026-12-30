/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.TwoCompileCounts

@[expose] public section

/-!
# Propagating singleton counts through two-height tests

At a checkpoint c counts all requests by role and d counts just the
tall ones. The two unchanged roles of a comparison account for two
requests, one tall. At the fourth and sixth changes the tall role is
specified, so fullness determines the counts on the pair. The two
intermediate capacity bounds then determine the counts at change two.
-/

namespace DSA.Hardness.Two.Counts
open Finset Tests

abbrev Census := ℕ → Fin 4 → ℕ

variable {m : ℕ} (c d : Census)

structure Step (n : ℕ) (s : Change m) : Prop where
  held : ∀ i, i ≠ s.role → c (n+1) i = c n i ∧ d (n+1) i = d n i
  fixed : ∀ k, (∀ x, s.delta x = k) → d (n+1) s.role = c (n+1) s.role * k
  cap : (∑ i, c (n+1) i) ≤ 4
  full : (n+1) % 2 = 0 → (∑ i, c (n+1) i) = 4 ∧ (∑ i, d (n+1) i) = 2

def Ready (n : ℕ) := n % 2 = 0 ∧ ∀ i, c n i = 1 ∧ d n i = SwapTable.bonus 0 i

private def Stable (a b : Fin 4) (n : ℕ) :=
  ∀ i, i ≠ a → i ≠ b → c n i = 1 ∧ d n i = SwapTable.bonus 0 i

private def Path (n k : ℕ) : Prop :=
  Ready c d (n+k) ∧ ∀ j, n ≤ j → j ≤ n+k → ∀ i, c j i = 1

variable {c d} {n : ℕ} {a b : Fin 4}

private theorem Stable.next {s : Change m} (u : Stable c d a b n) (step : Step c d n s)
    (hs : s.role = a ∨ s.role = b) : Stable c d a b (n+1) := by
  intro i ha hb
  obtain ⟨e,f⟩ := step.held i (by rcases hs with h|h <;> rw [h] <;> assumption)
  rw [e,f]
  exact u i ha hb

private theorem Stable.one (u : Stable c d a b n) (ha : c n a = 1) (hb : c n b = 1) :
    ∀ i, c n i = 1 := by
  intro i
  by_cases ea : i = a
  · exact ea ▸ ha
  by_cases eb : i = b
  · exact eb ▸ hb
  exact (u i ea eb).1

private theorem Stable.ready (u : Stable c d a b n) (hn : n % 2 = 0)
    (ha : c n a = 1) (hb : c n b = 1)
    (da : d n a = SwapTable.bonus 0 a) (db : d n b = SwapTable.bonus 0 b) :
    Ready c d n := by
  refine ⟨hn, ?_⟩
  intro i
  by_cases ea : i = a
  · rw [ea]
    exact ⟨ha,da⟩
  by_cases eb : i = b
  · rw [eb]
    exact ⟨hb,db⟩
  exact u i ea eb

private theorem Stable.sums (u : Stable c d a b n) (ab : a ≠ b)
    (ha : SwapTable.bonus 0 a = 0) (hb : SwapTable.bonus 0 b = 1) :
    (∑ i, c n i) = 2 + c n a + c n b ∧ (∑ i, d n i) = 1 + d n a + d n b := by
  let R := (univ.erase b).erase a
  have split (p : Fin 4 → ℕ) : (∑ i, p i) = (∑ i ∈ R, p i) + p a + p b := by
    rw [← sum_erase_add _ _ (mem_univ b),
        ← sum_erase_add _ _ (mem_erase.mpr ⟨ab, mem_univ _⟩ : a ∈ univ.erase b)]
  have out (i) (hi : i ∈ R) := u i (mem_erase.mp hi).1 (mem_erase.mp (mem_erase.mp hi).2).1
  have ec : (∑ i ∈ R, c n i) = 2 := by
    rw [sum_const_nat (m := 1) (fun i hi => (out i hi).1)]
    unfold R
    rw [card_erase_of_mem (mem_erase.mpr ⟨ab,mem_univ _⟩), card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
  have ed : (∑ i ∈ R, d n i) = 1 := by
    rw [sum_congr rfl (fun i hi => (out i hi).2)]
    have base := split (SwapTable.bonus 0)
    rw [ha,hb,show (∑ i, SwapTable.bonus 0 i) = 2 by decide] at base
    change (∑ i ∈ R, SwapTable.bonus 0 i) = 1
    omega
  rw [split (c n), split (d n), ec, ed]
  exact ⟨rfl,rfl⟩

private theorem six_path (ha : SwapTable.bonus 0 a = 0) (hb : SwapTable.bonus 0 b = 1)
    (f g : Bit m) (start : Ready c d n)
    (path : Along (Step c d) n (six a b f g)) : Path c d n 6 := by
  have ab : a ≠ b := by intro e; rw [e,hb] at ha; contradiction
  have even := start.1
  simp only [six, along_cons, along_nil, and_true] at path
  obtain ⟨s₁,s₂,s₃,s₄,s₅,s₆⟩ := path
  have u₀ : Stable c d a b n := fun i _ _ => start.2 i
  have u₁ := u₀.next s₁ (.inr rfl)
  have u₂ := u₁.next s₂ (.inl rfl)
  have u₃ := u₂.next s₃ (.inr rfl)
  have u₄ := u₃.next s₄ (.inl rfl)
  have u₅ := u₄.next s₅ (.inl rfl)
  have u₆ := u₅.next s₆ (.inr rfl)
  have first : c (n+1) a = 1 := (s₁.held a ab).1.trans (start.2 a).1
  have second := (s₂.held b ab.symm).1
  have third := (s₃.held a ab).1
  have fourth := s₄.held b ab.symm
  have fifth := (s₅.held b ab.symm).1
  have sixth := s₆.held a ab
  have lo : d (n+3) b = 0 := (s₃.fixed 0 (fun _ => rfl)).trans (Nat.mul_zero _)
  have hi : d (n+4) a = c (n+4) a := (s₄.fixed 1 (fun _ => rfl)).trans (Nat.mul_one _)
  have lo' : d (n+5) a = 0 := (s₅.fixed 0 (fun _ => rfl)).trans (Nat.mul_zero _)
  have hi' : d (n+6) b = c (n+6) b := (s₆.fixed 1 (fun _ => rfl)).trans (Nat.mul_one _)
  have fill₄ := s₄.full (by omega)
  have fill₆ := s₆.full (by omega)
  have sums₄ := u₄.sums ab ha hb
  have sums₆ := u₆.sums ab ha hb
  simp only [Nat.add_assoc, Nat.reduceAdd] at second third fourth fifth sixth fill₄ fill₆
  simp only [Nat.add_assoc, Nat.reduceAdd] at sums₄ sums₆ u₂ u₃ u₄ u₅ u₆
  have a₄ : c (n+4) a = 1 := by omega
  have b₄ : c (n+4) b = 1 := by omega
  have a₆ : c (n+6) a = 1 := by omega
  have b₆ : c (n+6) b = 1 := by omega
  have cap₁ := s₁.cap
  have fill₂ := (s₂.full (by omega)).1
  have cap₃ := s₃.cap
  have sums₁ := (u₁.sums ab ha hb).1
  have sums₂ := (u₂.sums ab ha hb).1
  have sums₃ := (u₃.sums ab ha hb).1
  simp only [Nat.add_assoc, Nat.reduceAdd] at fill₂ cap₃
  have p₁ := u₁.one first (by omega)
  have p₂ := u₂.one (by omega) (by omega)
  have p₃ := u₃.one (by omega) (by omega)
  have p₄ := u₄.one a₄ b₄
  have p₅ := u₅.one (by omega) (by omega)
  have p₆ := u₆.one a₆ b₆
  refine ⟨u₆.ready (by omega) a₆ b₆ (by omega) (by omega), ?_⟩
  intro j hj hk
  rcases (show j = n ∨ j = n+1 ∨ j = n+2 ∨ j = n+3 ∨ j = n+4 ∨ j = n+5 ∨ j = n+6 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun i => (start.2 i).1
  · exact p₁
  · exact p₂
  · exact p₃
  · exact p₄
  · exact p₅
  · exact p₆

private theorem switch_path (start : Ready c d n)
    (path : Along (Step c d) n (switch m)) : Path c d n 2 := by
  have even := start.1
  simp only [switch, along_cons, along_nil, and_true] at path
  obtain ⟨s₁,s₂⟩ := path
  have u₀ : Stable c d 3 2 n := fun i _ _ => start.2 i
  have u₁ := u₀.next s₁ (.inr rfl)
  have u₂ : Stable c d 3 2 (n+2) := u₁.next s₂ (.inl rfl)
  have first : c (n+1) 3 = 1 := (s₁.held 3 (by decide : (3 : Fin 4) ≠ 2)).1.trans (start.2 3).1
  have second : c (n+2) 2 = c (n+1) 2 ∧ d (n+2) 2 = d (n+1) 2 :=
    s₂.held 2 (by decide : (2 : Fin 4) ≠ 3)
  have lo : d (n+2) 3 = 0 := (s₂.fixed 0 (fun _ => rfl)).trans (Nat.mul_zero _)
  have hi : d (n+1) 2 = c (n+1) 2 := (s₁.fixed 1 (fun _ => rfl)).trans (Nat.mul_one _)
  have fill := s₂.full (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at fill
  have sums := u₂.sums (by decide) rfl rfl
  have a₂ : c (n+2) 3 = 1 := by omega
  have b₂ : c (n+2) 2 = 1 := by omega
  refine ⟨u₂.ready (by omega) a₂ b₂ lo (show d (n+2) 2 = 1 by omega), ?_⟩
  intro j hj hk
  rcases (show j = n ∨ j = n+1 ∨ j = n+2 by omega) with rfl | rfl | rfl
  · exact fun i => (start.2 i).1
  · exact u₁.one first (by omega)
  · exact u₂.one a₂ b₂

private theorem gate_path (g : Gate m) (valid : g.Valid) (start : Ready c d n)
    (path : Along (Step c d) n g.steps) : Path c d n g.steps.length := by
  cases g with
  | link => exact switch_path start path
  | check a b f g =>
    have table : ∀ i j : Fin 4, i.val+1 = j.val ∨ j.val+1 = i.val →
        (tall i = true → SwapTable.bonus 0 j = 0 ∧ SwapTable.bonus 0 i = 1) ∧
        (tall i = false → SwapTable.bonus 0 i = 0 ∧ SwapTable.bonus 0 j = 1) := by decide
    have test := table a b valid
    simp only [Gate.steps] at path ⊢
    split at path
    · rename_i h
      rw [ite_eq_left h]
      exact six_path (test.1 h).1 (test.1 h).2 _ _ start path
    · rename_i h
      rw [ite_eq_right h]
      have ht := test.2 (Bool.eq_false_iff.mpr h)
      exact six_path ht.1 ht.2 _ _ start path

private theorem gates_path (G : List (Gate m)) (valid : ∀ g ∈ G, g.Valid)
    (start : Ready c d n) (path : Along (Step c d) n (steps G)) :
    Path c d n (steps G).length := by
  induction G generalizing n with
  | nil =>
    refine ⟨start, fun j hj hk => ?_⟩
    change j ≤ n+0 at hk
    rw [show j = n by omega]
    exact fun i => (start.2 i).1
  | cons g G ih =>
    rw [show steps (g :: G) = g.steps ++ steps G from List.flatMap_cons, along_append] at path
    obtain ⟨mid, left⟩ := gate_path g (valid g (by simp)) start path.1
    obtain ⟨last, right⟩ := ih (fun a ha => valid a (by simp [ha])) mid path.2
    rw [show steps (g :: G) = g.steps ++ steps G from List.flatMap_cons, List.length_append]
    unfold Path
    rw [← Nat.add_assoc]
    refine ⟨last, fun j hj hk => ?_⟩
    by_cases h : j ≤ n + g.steps.length
    · exact left j hj h
    · exact right j (by omega) hk

theorem one (G : List (Gate m)) (valid : ∀ g ∈ G, g.Valid)
    (start : Ready c d 0) (path : Along (Step c d) 0 (steps G)) :
    ∀ j, j ≤ (steps G).length → ∀ i, c j i = 1 :=
  fun j hj => (gates_path G valid start path).2 j (Nat.zero_le _) (by omega)

end DSA.Hardness.Two.Counts
