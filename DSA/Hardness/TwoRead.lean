/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.TwoSimulate
public import DSA.Hardness.TwoCounts
public import DSA.Hardness.TwoProgram
public import DSA.Hardness.TestRead

@[expose] public section

/-!
# Recovering a matching from two-height tests

A room is described by a fixed subset of the actual job identities.
The only local assumptions are a capacity bound at all slots and
fullness at the even checkpoints. We derive the ranks and their
orders, then read the common marked set using the logical history.
-/

namespace DSA.Hardness.Two
open Tests Finset

variable {m q h L : ℕ} {R : Type}

section
variable (G : List (Gate m)) (q h : ℕ) (hm : 0 < m) (hh : 3 ≤ h)
  (valid : ∀ g ∈ G, g.Valid)

include valid in
theorem observations :
    let C := compile (steps G) q h hm hh
    ∀ f : R → Finset C.Job,
    (∀ i j, i ≠ j → Disjoint (f i) (f j)) →
    (∀ i t, (∑ k ∈ C.tape.present (f i) t, C.tape.height k) ≤ 4*h+2) →
    (∀ i n, n ≤ C.last → n % 2 = 0 →
      (∑ k ∈ C.tape.present (f i) (C.checkpoint n), C.tape.height k) = 4*h+2) →
    ∃ r : History m R, r.ht 0 = normal m h ∧ Inj (r.x 0) ∧
      Along (Observe r q h) 0 (steps G) := by
  intro C f sep cap full
  let clamp (n : ℕ) := 16 + min n (steps G).length
  have one (n : ℕ) (a : Fin 4) (i : R) :
      ∃! x, C.current (clamp n) a x ∈ f i :=
    unique_rank G q h hm hh valid (f i) (cap i) (full i) _
      (by unfold clamp; omega) (by rw [compile_last]; unfold clamp; omega) a
  choose x pick using fun n a i => (one n a i).exists
  have selected (n : ℕ) (hn : n ≤ (steps G).length) (a : Fin 4) (i : R) :
      C.current (16+n) a (x n a i) ∈ f i := by
    simpa only [clamp,min_eq_left hn] using pick n a i
  have unique (n : ℕ) (hn : n ≤ (steps G).length) (a : Fin 4) (i : R)
      (z : Fin m) (hz : C.current (16+n) a z ∈ f i) : z = x n a i :=
    (one n a i).unique (by simpa only [clamp,min_eq_left hn] using hz) (pick n a i)
  have inj (n : ℕ) : Inj (x n) := by
    intro a i j e
    by_contra ne
    have mem := pick n a i
    rw [e] at mem
    exact disjoint_left.mp (sep i j ne) mem (pick n a j)
  let r : History m R := ⟨x,Two.level (steps G) q h hm hh⟩
  refine ⟨r, Two.level_zero _ _ _ _ _, inj 0, ?_⟩
  intro n s hs
  have lev := Two.level_along (steps G) q h hm hh n s hs
  rw [Nat.zero_add] at lev ⊢
  obtain ⟨hn,e⟩ := List.getElem?_eq_some_iff.mp hs
  have act := (Two.action_eq (steps G) n hn).trans e
  have ht : 16+n+1 ≤ C.last := by rw [compile_last]; omega
  have repl (a) : C.replace (16+n+1) a = decide (a = s.role) := by
    rw [show 16+n+1 = 17+n by omega,Two.compile_replace,act]
  refine ⟨lev, inj _, ?_, ?_, ?_⟩
  · intro a ha
    funext i
    apply unique n hn.le a i
    rw [← C.current_stay (16+n) a _ (by simp [repl,ha])]
    exact selected _ hn a i
  · intro i
    have four (t : ℕ) : (C.tape.present (f i) t).card ≤ 4 := by
      apply Swap.capacity hh
      have low := sum_le_sum (s := C.tape.present (f i) t)
        (fun j _ => (compile_bounds G q h hm hh j).1)
      rw [sum_const,smul_eq_mul] at low
      exact low.trans (cap i t)
    have order := C.delay_order_of_card (f i) four ht s.role (fun a => by simp [repl])
      _ _ (selected n hn.le _ i) (selected (n+1) hn _ i)
      (fun a _ => ⟨_,selected n hn.le a i⟩)
    rw [show 16+n+1 = 17+n by omega,Two.compile_delay,Two.compile_delay,act] at order
    exact order
  · intro he i
    have single (a) : C.ranks (f i) (16+n+1) a = {x (n+1) a i} := by
      ext z
      rw [Calendar.mem_ranks,mem_singleton]
      exact ⟨unique _ hn a i z, fun e => e.symm ▸ selected _ hn a i⟩
    have eq := full i _ ht (by omega)
    rw [Calendar.present_sum _ _ _ ht] at eq
    simp only [single,sum_singleton] at eq
    exact eq

end

variable {v W : Fin 3 → Fin m → Fin q}

theorem program_reads (hq : q ≤ m) (hL : m ≤ 2^L) (hw : Lists v W)
    (hm : 0 < m) (hh : 3 ≤ h) {R : Type} [Fintype R] :
    let C := compile (steps (Two.program v W L)) q h hm hh
    ∀ f : R → Finset C.Job,
    (∀ i j, i ≠ j → Disjoint (f i) (f j)) →
    (∀ i t, (∑ k ∈ C.tape.present (f i) t, C.tape.height k) ≤ 4*h+2) →
    (∀ i n, n ≤ C.last → n % 2 = 0 →
      (∑ k ∈ C.tape.present (f i) (C.checkpoint n), C.tape.height k) = 4*h+2) →
    Fintype.card R ≤ m ∧ ∃ M : Finset (Fin m),
      (∀ g, Set.InjOn (v g) ↑M) ∧ q - (m - Fintype.card R) ≤ M.card := by
  intro C f sep cap full
  have valid := program_valid v W L
  obtain ⟨r,start,inj,obs⟩ := observations _ q h hm hh valid f sep cap full
  have p := logical_walk valid rfl start inj obs
  rw [code_program] at p
  obtain ⟨t,run⟩ := p.run
  exact (History.control (by decide : 6 ≤ 6) hL run).extract hq hL hw.start

end DSA.Hardness.Two
