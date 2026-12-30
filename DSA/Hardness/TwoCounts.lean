/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.TwoCountsPath
public import DSA.Hardness.SwapTableCounts

@[expose] public section

/-!
# Reading a room of the compiled two-height calendar

The subset f fixes the job identities in the room. At each checkpoint
the ranks of current jobs in f give the total and tall counts per role.
The capacity bound is required throughout. Only even checkpoints are
required to be full.
-/

namespace DSA.Hardness.Two
open Finset Tests

namespace Counts
variable {m h : ℕ} (C : Calendar m) (f : Finset C.Job)

noncomputable def extras (h n : ℕ) (a : Fin 4) :=
  ∑ x ∈ C.ranks f n a, (C.tape.height (C.current n a x) - h)

theorem extras_eq (n : ℕ) (a : Fin 4) (k : ℕ)
    (ht : ∀ x, C.tape.height (C.current n a x) = h + k) :
    extras C f h n a = C.count f n a * k := by
  unfold extras
  exact sum_const_nat (fun x _ => by rw [ht, Nat.add_sub_cancel_left])

theorem four (hh : 3 ≤ h) (low : ∀ i, h ≤ C.tape.height i)
    (cap : ∀ t, (∑ i ∈ C.tape.present f t, C.tape.height i) ≤ 4*h+2)
    (n : ℕ) (hn : n ≤ C.last) : (∑ a, C.count f n a) ≤ 4 := by
  rw [← C.present_card f n hn]
  apply Swap.capacity hh
  have hc := sum_le_sum (s := C.tape.present f (C.checkpoint n)) (fun i _ => low i)
  rw [sum_const, smul_eq_mul] at hc
  exact hc.trans (cap _)

theorem filled (hh : 3 ≤ h) (bounds : ∀ i, h ≤ C.tape.height i ∧ C.tape.height i ≤ h+1)
    (n : ℕ) (hn : n ≤ C.last)
    (load : (∑ i ∈ C.tape.present f (C.checkpoint n), C.tape.height i) = 4*h+2) :
    (∑ a, C.count f n a) = 4 ∧ (∑ a, extras C f h n a) = 2 := by
  let s := C.tape.present f (C.checkpoint n)
  let d := ∑ i ∈ s, (C.tape.height i - h)
  have hd : d ≤ s.card := by
    rw [card_eq_sum_ones]
    exact sum_le_sum (fun i _ => by have := bounds i; omega)
  have eq : s.card*h + d = 4*h+2 := by
    have e : (∑ i ∈ s, h) = s.card*h := by rw [sum_const,smul_eq_mul]
    rw [← e, ← load]
    unfold d
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    exact fun i _ => Nat.add_sub_of_le (bounds i).1
  have hi := Swap.capacity (n := s.card) hh (by omega)
  have lo : 4 ≤ s.card := by
    by_contra! hsmall
    have := Nat.mul_le_mul_right h (show s.card ≤ 3 by omega)
    omega
  have hc : s.card = 4 := by omega
  rw [hc] at eq
  rw [← C.present_card f n hn]
  refine ⟨hc,?_⟩
  have exact_d : d = 2 := by omega
  exact (C.present_sum f n hn (fun i => C.tape.height i - h)).symm.trans exact_d

theorem start (hh : 3 ≤ h) (long : 16 ≤ C.last)
    (ht : ∀ n, n < 17 → ∀ a x, C.tape.height (C.current n a x) = SwapTable.height h n a)
    (hr : ∀ n, n < 17 → ∀ a, C.replace n a = SwapTable.replace n a)
    (cap : ∀ t, (∑ i ∈ C.tape.present f t, C.tape.height i) ≤ 4*h+2)
    (full : ∀ n, n ≤ C.last → n % 2 = 0 →
      (∑ i ∈ C.tape.present f (C.checkpoint n), C.tape.height i) = 4*h+2) :
    ∀ a, C.count f 16 a = 1 := by
  have eq (n : ℕ) (hn : n < 17) :=
    C.present_height f n (by omega) (SwapTable.height h n) (ht n hn)
  refine SwapTable.roles hh (C.count f) ?_ ?_ ?_
  · intro j hj
    exact (eq (2*j) (by omega)).symm.trans (full (2*j) (by omega) (by omega))
  · intro n hn
    exact (eq n hn).symm.le.trans (cap (C.checkpoint n))
  · intro n hn a ha
    exact C.count_stay f n a ((hr _ (by omega) a).trans ha)

end Counts

variable {m : ℕ} (G : List (Gate m)) (q h : ℕ) (hm : 0 < m) (hh : 3 ≤ h)
  (valid : ∀ g ∈ G, g.Valid)

private theorem counts_path :
    let C := compile (steps G) q h hm hh
    ∀ f : Finset C.Job,
    (∀ t, (∑ i ∈ C.tape.present f t, C.tape.height i) ≤ 4*h+2) →
    (∀ n, n ≤ C.last → n % 2 = 0 →
      (∑ i ∈ C.tape.present f (C.checkpoint n), C.tape.height i) = 4*h+2) →
    Along (Counts.Step (fun j => C.count f (16+j))
      (fun j => Counts.extras C f h (16+j))) 0 (steps G) := by
  intro C f cap full i s hs
  rw [Nat.zero_add]
  obtain ⟨hi,e⟩ := List.getElem?_eq_some_iff.mp hs
  have act := (action_eq (steps G) i hi).trans e
  have hn : 16+i+1 ≤ C.last := by rw [compile_last]; omega
  have step (a) : C.replace (16+i+1) a = decide (a = s.role) := by
    rw [show 16+i+1 = 17+i by omega, compile_replace, act]
  refine ⟨?_, ?_, Counts.four C f hh (fun j => (compile_bounds G q h hm hh j).1) cap (16+i+1) hn, ?_⟩
  · intro a ha
    have stay : C.replace (16+i+1) a = false := by simp [step, ha]
    refine ⟨C.count_stay f _ _ stay, ?_⟩
    change Counts.extras C f h (16+i+1) a = Counts.extras C f h (16+i) a
    unfold Counts.extras
    rw [C.ranks_stay f _ _ stay]
    exact sum_congr rfl (fun x _ => by rw [C.current_stay _ _ _ stay])
  · intro k hk
    apply Counts.extras_eq
    intro x
    have repl : C.replace (16+i+1) s.role = true := by simp [step]
    change C.height (C.step (C.current (16+i+1) s.role x)) (C.role _) (C.rank _) = _
    rw [C.current_eq _ hn _ _ repl, C.role_current, C.rank_current,
      show 16+i+1 = 17+i by omega, compile_height, act, Change.height, hk]
  · intro he
    exact Counts.filled C f hh (compile_bounds G q h hm hh) (16+i+1) hn (full (16+i+1) hn (by omega))

include valid

theorem count_one :
    let C := compile (steps G) q h hm hh
    ∀ f : Finset C.Job,
    (∀ t, (∑ i ∈ C.tape.present f t, C.tape.height i) ≤ 4*h+2) →
    (∀ n, n ≤ C.last → n % 2 = 0 →
      (∑ i ∈ C.tape.present f (C.checkpoint n), C.tape.height i) = 4*h+2) →
    ∀ n, 16 ≤ n → n ≤ C.last → ∀ a, C.count f n a = 1 := by
  intro C f cap full n hn hl a
  have one : ∀ i, C.count f 16 i = 1 := by
    refine Counts.start C f hh (by rw [compile_last]; omega)
      (fun n hn => initial_height (steps G) q h hm hh hn) ?_ cap full
    intro n hn i
    simp only [C, compile, ite_eq_left hn]
  have ready : Counts.Ready (fun j => C.count f (16+j)) (fun j => Counts.extras C f h (16+j)) 0 := by
    refine ⟨rfl, fun i => ⟨one i,?_⟩⟩
    change Counts.extras C f h 16 i = SwapTable.bonus 0 i
    rw [Counts.extras_eq _ _ _ i (SwapTable.bonus 0 i), one, one_mul]
    intro x
    exact (initial_height (steps G) q h hm hh (n := 16) (by decide) i x).trans
      (SwapTable.height_end h i)
  rw [compile_last] at hl
  have eq := Counts.one G valid ready (counts_path G q h hm hh f cap full) (n-16) (by omega) a
  change C.count f (16+(n-16)) a = 1 at eq
  rwa [Nat.add_sub_of_le hn] at eq

theorem unique_rank :
    let C := compile (steps G) q h hm hh
    ∀ f : Finset C.Job,
    (∀ t, (∑ i ∈ C.tape.present f t, C.tape.height i) ≤ 4*h+2) →
    (∀ n, n ≤ C.last → n % 2 = 0 →
      (∑ i ∈ C.tape.present f (C.checkpoint n), C.tape.height i) = 4*h+2) →
    ∀ n, 16 ≤ n → n ≤ C.last → ∀ a, ∃! x, C.current n a x ∈ f := by
  intro C f cap full n hn hl a
  obtain ⟨x,hx⟩ := card_eq_one.mp (count_one G q h hm hh valid f cap full n hn hl a)
  refine ⟨x, ?_, ?_⟩
  · change C.current n a x ∈ f
    rw [← C.mem_ranks, hx]
    exact mem_singleton_self x
  · intro y hy
    rwa [← C.mem_ranks, hx, mem_singleton] at hy

end DSA.Hardness.Two
