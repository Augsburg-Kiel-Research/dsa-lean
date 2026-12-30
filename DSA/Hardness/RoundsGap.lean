/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Rounds
public import DSA.Hardness.Canonical
public import DSA.Hardness.FormulaGap
public import DSA.Hardness.TestRead
public import DSA.Hardness.TestSeat

@[expose] public section

/-!
# Round-SAP and Round-UFP with demands in {5, 6, 7}

On separate copies the test program is the entire instance. No spacing
prefix or padding of the matching is needed. We use the exact number
of later checkpoints to give the loss even for short test programs.
-/

namespace DSA.Hardness
open Finset

namespace Tests

variable {m q N L : ℕ} {v W : Fin 3 → Fin m → Fin q}

def copies (v W : Fin 3 → Fin m → Fin q) (L : ℕ) (hm : 0 < m) :=
  compile (program v W L) q 6 hm (by decide)

theorem copies_demands (hm : 0 < m) (i : (copies v W L hm).Job) :
    (copies v W L hm).tape.height i ∈ ({5,6,7} : Finset ℕ) := by
  have := compile_bounds (program v W L) q 6 hm (by decide) i
  simp only [copies, mem_insert, mem_singleton]
  omega

theorem copies_lower (hm : 0 < m) (hf : (copies v W L hm).tape.RoundUFP N 24) : m ≤ N :=
  (compile_prepared (program v W L) q 6 hm (by decide)).checks.lower_bound (by decide) hf

theorem copies_yes (hm : 0 < m) (L : ℕ) (p : Plan v W 1) :
    (copies v W L hm).tape.RoundSAP m 24 :=
  program_layout p L hm (by decide : 6 ≤ 6)

/-- An assignment to N copies misses at most (127 + 224L)(N − m) values. -/
theorem copies_decode (hm : 0 < m) (hq : q ≤ m) (hL : m ≤ 2^L) (hw : Lists v W)
    (hf : (copies v W L hm).tape.RoundUFP N 24) :
    m ≤ N ∧ ∃ A : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑A) ∧
      q - A.card ≤ (127 + 224*L)*(N-m) := by
  have read : (compile_prepared (program v W L) q 6 hm (by decide)).checks.Reads v :=
    program_reads hq hL hw hm (by decide : 6 ≤ 6)
  obtain ⟨le,A,inj,loss⟩ :=
    (compile_prepared (program v W L) q 6 hm (by decide)).checks.decode read (by decide) hf
  rw [program_later, show 16*6 + 4*(56*L+8) - 1 = 127 + 224*L by omega] at loss
  exact ⟨le,A,inj,loss⟩

theorem copies_gap {γ : ℝ} {D : ℕ} (hm : 0 < m) (hq : q ≤ m) (hL : m ≤ 2^L)
    (hw : Lists v W) (hD : 127 + 224*L ≤ D)
    (deficit : ∀ A : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑A) →
      γ*m ≤ ((q - A.card : ℕ) : ℝ))
    (hf : (copies v W L hm).tape.RoundUFP N 24) :
    (1 + γ / D) * m ≤ (N : ℝ) := by
  obtain ⟨le,A,inj,loss⟩ := copies_decode hm hq hL hw hf
  have h := (deficit A inj).trans (Nat.cast_le.mpr (loss.trans (Nat.mul_le_mul_right _ hD)))
  rw [Nat.cast_mul, Nat.cast_sub le] at h
  have hd : 0 < D := by omega
  rw [add_mul, one_mul, div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  exact h.trans_eq (mul_comm _ _)

/-- The bound with coefficient 351 holds for every positive bit length. -/
theorem copies_gap_351 {γ : ℝ} (hm : 0 < m) (hq : q ≤ m) (hL : m ≤ 2^L)
    (pos : 0 < L) (hw : Lists v W)
    (deficit : ∀ A : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑A) →
      γ*m ≤ ((q - A.card : ℕ) : ℝ))
    (hf : (copies v W L hm).tape.RoundUFP N 24) :
    (1 + γ / (351 * L)) * m ≤ (N : ℝ) := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    copies_gap (D := 351*L) hm hq hL hw (by omega) deficit hf

end Tests

namespace Triples.Rounds
open Tests

variable {M V b N : ℕ} (F : Formula M V) (hM : 0 < M)

def bits (M : ℕ) := Nat.clog 2 (21*M)

def tests := copies (values 0 F) (witnesses 0 F) (bits M) (by omega)

def output := (tests F hM).tape

theorem counts :
    Fintype.card (tests F hM).Job = (56*bits M+18)*(21*M) ∧
    (output F hM).T + 1 = 56*bits M*(21*M)+16 :=
  ⟨program_jobs (values 0 F) (witnesses 0 F) (bits M) 6 (by omega) (by decide),
   program_slots (values 0 F) (witnesses 0 F) (bits M) 6 (by omega) (by decide)⟩

theorem demands (i : (tests F hM).Job) :
    (output F hM).height i ∈ ({5,6,7} : Finset ℕ) :=
  copies_demands (v := values 0 F) (W := witnesses 0 F) (L := bits M) (by omega) i

variable {F}

theorem lower (hf : (output F hM).RoundUFP N 24) : 21*M ≤ N :=
  copies_lower (v := values 0 F) (W := witnesses 0 F) (L := bits M) (by omega) hf

theorem yes {a : Fin V → Bool} (ha : F.Satisfies a) : (output F hM).RoundSAP (21*M) 24 := by
  obtain ⟨A,hA,hq⟩ := padded_perfect 0 F ha
  obtain ⟨plan⟩ := plan_of_matching _ (by omega) (canonical_lists 0 F) A hA hq
  exact copies_yes (by omega) (bits M) plan

theorem sound (hb : F.Bounded b) (hf : (output F hM).RoundUFP N 24) :
    ∃ a : Fin V → Bool,
      (F.violated a).card ≤ max 1 (b/2) * ((127 + 224*bits M)*(N-21*M)) := by
  obtain ⟨_,A,inj,loss⟩ := copies_decode (L := bits M) (by omega) (by omega)
    (Nat.le_pow_clog (by decide) _) (canonical_lists 0 F) hf
  obtain ⟨a,ha⟩ := padded_sound 0 F hb A inj
  exact ⟨a, ha.trans (Nat.mul_le_mul_left _ loss)⟩

/-- At the lower bound the assignment problem already decides satisfiability. -/
theorem ufp_iff : (output F hM).RoundUFP (21*M) 24 ↔ ∃ a, F.Satisfies a := by
  constructor
  · intro hf
    have bounded : F.Bounded (3*M) := by
      intro i
      exact (card_filter_le _ _).trans (by simp [Occ,Nat.mul_comm])
    obtain ⟨a,ha⟩ := sound hM bounded hf
    rw [Nat.sub_self, mul_zero, mul_zero] at ha
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero ha)
    refine ⟨a,?_⟩
    intro c
    by_contra hn
    have hc : c ∈ F.violated a := mem_filter.mpr ⟨mem_univ _,fun j hj => hn ⟨j,hj⟩⟩
    simp [he] at hc
  · rintro ⟨a,ha⟩
    exact (yes hM ha).ufp

theorem sap_iff : (output F hM).RoundSAP (21*M) 24 ↔ ∃ a, F.Satisfies a :=
  ⟨fun h => (ufp_iff hM).mp h.ufp, fun ⟨_,ha⟩ => yes hM ha⟩

include hM in
theorem bits_lower : 5 ≤ bits M := by
  have l : 21*M ≤ 2 ^ bits M := Nat.le_pow_clog (by decide) _
  by_contra! h
  have t := Nat.pow_le_pow_right (by decide : 0 < 2) (show bits M ≤ 4 by omega)
  norm_num at t
  omega

/-- Already the unpadded formula has at least 21 rows, hence L ≥ 5.
Consequently 127 + 224L ≤ 250L. -/
theorem gap {β : ℝ} (hb : F.Bounded b) (hβ : 0 < β)
    (bad : ∀ a, β*M ≤ (F.violated a).card) (hf : (output F hM).RoundUFP N 24) :
    (1 + fraction β 21 b / (250 * bits M)) * (21*M : ℕ) ≤ (N : ℝ) := by
  have s := canonical_source 0 F hb
  have h := copies_gap (D := 250*bits M) (L := bits M) (by omega) s.size
    (Nat.le_pow_clog (by decide) _) s.lists (by have := bits_lower hM; omega)
    (s.deficit (by decide : 0 < 21) le_rfl hβ bad) hf
  simpa only [Nat.add_zero, Nat.cast_mul, Nat.cast_ofNat] using h

theorem gap_sap {β : ℝ} (hb : F.Bounded b) (hβ : 0 < β)
    (bad : ∀ a, β*M ≤ (F.violated a).card) (hf : (output F hM).RoundSAP N 24) :
    (1 + fraction β 21 b / (250 * bits M)) * (21*M : ℕ) ≤ (N : ℝ) :=
  gap hM hb hβ bad hf.ufp

end Triples.Rounds
end DSA.Hardness
