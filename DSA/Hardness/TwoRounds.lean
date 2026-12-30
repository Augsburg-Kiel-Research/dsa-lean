/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.TwoRoundsLoss
public import DSA.Hardness.TwoSeat
public import DSA.Hardness.TwoRead
public import DSA.Hardness.RoundsGap

@[expose] public section

/-!
# Round-SAP and Round-UFP with demands three and four

The capacity is fourteen on every edge of every copy. A matching
gives a contiguous allocation. Conversely even an assignment without
contiguity yields a matching, by using all copies that are full at
each of the 42L+11 even checkpoints.
-/

namespace DSA.Hardness
open Finset

namespace Two

variable {m q N L : ℕ} {v W : Fin 3 → Fin m → Fin q}

theorem copies_yes (hm : 0 < m) (L : ℕ) (p : Plan v W 1) :
    (copies v W L hm).tape.RoundSAP m 14 :=
  program_layout p L hm (by decide : 3 ≤ 3)

/-- Counting all copies first saves one unit in the coefficient. -/
theorem copies_decode (hm : 0 < m) (hq : q ≤ m) (hL : m ≤ 2^L) (hw : Lists v W)
    (hf : (copies v W L hm).tape.RoundUFP N 14) :
    m ≤ N ∧ ∃ A : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑A) ∧
      q - A.card ≤ (420*L+109)*(N-m) := by
  have le := copies_lower hm hf
  obtain ⟨f,cap⟩ := hf
  obtain ⟨A,ha,reg⟩ := copies_regular hm hw cap
  have sep (r s : ↥A) (hne : r ≠ s) :
      Disjoint (Prefix.bucket f r.val) (Prefix.bucket f s.val) := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    exact hne (Subtype.ext ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))
  obtain ⟨size,B,inj,card⟩ := program_reads hq hL hw hm (by decide : 3 ≤ 3)
    (fun r : ↥A => Prefix.bucket f r.val) sep (fun r => cap r.val) (fun r => reg _ r.property)
  rw [Fintype.card_coe] at size card
  refine ⟨le,B,inj,?_⟩
  rw [show 420*L+110 = (420*L+109)+1 by omega, Nat.add_mul,Nat.one_mul] at ha
  omega

theorem copies_gap {γ : ℝ} {D : ℕ} (hm : 0 < m) (hq : q ≤ m) (hL : m ≤ 2^L)
    (hw : Lists v W) (hD : 420*L+109 ≤ D)
    (deficit : ∀ A : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑A) →
      γ*m ≤ ((q - A.card : ℕ) : ℝ))
    (hf : (copies v W L hm).tape.RoundUFP N 14) :
    (1 + γ / D) * m ≤ (N : ℝ) := by
  obtain ⟨le,A,inj,loss⟩ := copies_decode hm hq hL hw hf
  have h := (deficit A inj).trans (Nat.cast_le.mpr (loss.trans (Nat.mul_le_mul_right _ hD)))
  rw [Nat.cast_mul, Nat.cast_sub le] at h
  have hd : 0 < D := by omega
  rw [add_mul, one_mul, div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  exact h.trans_eq (mul_comm _ _)

/-- The bound with coefficient 529 holds for every positive bit length. -/
theorem copies_gap_529 {γ : ℝ} (hm : 0 < m) (hq : q ≤ m) (hL : m ≤ 2^L)
    (pos : 0 < L) (hw : Lists v W)
    (deficit : ∀ A : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑A) →
      γ*m ≤ ((q - A.card : ℕ) : ℝ))
    (hf : (copies v W L hm).tape.RoundUFP N 14) :
    (1 + γ / (529 * L)) * m ≤ (N : ℝ) := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    copies_gap (D := 529*L) hm hq hL hw (by omega) deficit hf

end Two

namespace Triples.TwoRounds
open Two

variable {M V b N : ℕ} (F : Formula M V) (hM : 0 < M)

abbrev bits (M : ℕ) := Rounds.bits M

def tests := copies (values 0 F) (witnesses 0 F) (bits M) (by omega)

def output := (tests F hM).tape

theorem counts :
    Fintype.card (tests F hM).Job = (84*bits M+24)*(21*M) ∧
    (output F hM).T + 1 = 84*bits M*(21*M)+25 :=
  ⟨program_jobs (values 0 F) (witnesses 0 F) (bits M) 3 (by omega) (by decide),
   program_slots (values 0 F) (witnesses 0 F) (bits M) 3 (by omega) (by decide)⟩

theorem demands (i : (tests F hM).Job) :
    (output F hM).height i ∈ ({3,4} : Finset ℕ) :=
  copies_demands (v := values 0 F) (W := witnesses 0 F) (L := bits M) (by omega) i

theorem peak : (output F hM).input.peak = (((21*M)*14 : ℕ) : ℚ) :=
  program_peak (canonical_lists 0 F) (bits M) (by omega) (by decide : 3 ≤ 3)

variable {F}

theorem lower (hf : (output F hM).RoundUFP N 14) : 21*M ≤ N :=
  copies_lower (v := values 0 F) (W := witnesses 0 F) (L := bits M) (by omega) hf

theorem yes {a : Fin V → Bool} (ha : F.Satisfies a) : (output F hM).RoundSAP (21*M) 14 := by
  obtain ⟨A,hA,hq⟩ := padded_perfect 0 F ha
  obtain ⟨plan⟩ := plan_of_matching _ (by omega) (canonical_lists 0 F) A hA hq
  exact copies_yes (by omega) (bits M) plan

theorem sound (hb : F.Bounded b) (hf : (output F hM).RoundUFP N 14) :
    ∃ a : Fin V → Bool,
      (F.violated a).card ≤ max 1 (b/2) * ((420*bits M+109)*(N-21*M)) := by
  obtain ⟨_,A,inj,loss⟩ := copies_decode (L := bits M) (by omega) (by omega)
    (Nat.le_pow_clog (by decide) _) (canonical_lists 0 F) hf
  obtain ⟨a,ha⟩ := padded_sound 0 F hb A inj
  exact ⟨a, ha.trans (Nat.mul_le_mul_left _ loss)⟩

/-- At the lower bound the assignment problem already decides satisfiability. -/
theorem ufp_iff : (output F hM).RoundUFP (21*M) 14 ↔ ∃ a, F.Satisfies a := by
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

theorem sap_iff : (output F hM).RoundSAP (21*M) 14 ↔ ∃ a, F.Satisfies a :=
  ⟨fun h => (ufp_iff hM).mp h.ufp, fun ⟨_,ha⟩ => yes hM ha⟩

include hM in
theorem bits_lower : 5 ≤ bits M := Rounds.bits_lower hM

/-- Already the unpadded formula has at least 21 rows, hence L ≥ 5.
Consequently 420L + 109 ≤ 442L. -/
theorem gap {β : ℝ} (hb : F.Bounded b) (hβ : 0 < β)
    (bad : ∀ a, β*M ≤ (F.violated a).card) (hf : (output F hM).RoundUFP N 14) :
    (1 + fraction β 21 b / (442 * bits M)) * (21*M : ℕ) ≤ (N : ℝ) := by
  have s := canonical_source 0 F hb
  have h := copies_gap (D := 442*bits M) (L := bits M) (by omega) s.size
    (Nat.le_pow_clog (by decide) _) s.lists (by have := bits_lower hM; omega)
    (s.deficit (by decide : 0 < 21) le_rfl hβ bad) hf
  simpa only [Nat.add_zero, Nat.cast_mul, Nat.cast_ofNat] using h

theorem gap_sap {β : ℝ} (hb : F.Bounded b) (hβ : 0 < β)
    (bad : ∀ a, β*M ≤ (F.violated a).card) (hf : (output F hM).RoundSAP N 14) :
    (1 + fraction β 21 b / (442 * bits M)) * (21*M : ℕ) ≤ (N : ℝ) :=
  gap hM hb hβ bad hf.ufp

end Triples.TwoRounds
end DSA.Hardness
