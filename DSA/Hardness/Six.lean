/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.GridPlace
public import DSA.Hardness.GridMiddlePlace
public import DSA.Hardness.TestSeat
public import DSA.Hardness.TestPeak
public import DSA.Hardness.CompileCounts

@[expose] public section

/-!
# The grid without division rounds

Arbitrary positive parent heights are allowed in the absence of
divisions. Each parent lives through the row events, then gives its
entire interval to one test room.
-/

namespace DSA.Hardness.Grid
open Finset Spacing

variable {m q u a w : ℕ} {I : Type} (R : Type) [Fintype R]

def plain (hw : 0 < w) : Prefix.Built where
  J := R
  finite := inferInstance
  P := {
    T := 0
    start _ := 0
    stop _ := 1
    height _ := w
    red _ := true
    valid _ := by decide
    pos _ := hw
    endBy _ := by decide
  }
  y _ := 0

def simple (ha : 0 < a) (S : Prefix I) :
    Middle u a ((plain (Block u) (show 0 < 2*a by omega)).P.splice S) where
  parent := (Equiv.mk (fun r : Block u => ⟨r,rfl⟩) Subtype.val
    (fun _ => rfl) (fun _ => rfl)).trans (firstSplice _ S)
  size _ := rfl

theorem simple_parent (ha : 0 < a) (S : Prefix I) (r : Block u) :
    ((simple ha S).parent r).val = Sum.inl r := rfl

def sixTests (v W : Fin 3 → Fin m → Fin q) (L : ℕ) (hm : 0 < m) :=
  Tests.compile (Tests.program v W L) q 6 hm (by decide)

def six (hu : 0 < u) (v W : Fin 3 → Fin m → Fin q) (L : ℕ) (hm : 0 < m) :=
  tape hu (by decide : 0 < 12)
    (simple (u := u) (by decide : 0 < 12) (sixTests v W L hm).tape)

theorem plain_uniform (hw : 0 < w) : (plain R hw).P.Uniform w := fun _ => rfl

theorem plain_red (hw : 0 < w) : (reds (plain R hw).P).card = Fintype.card R := by
  have h : reds (plain R hw).P = univ := filter_true_of_mem fun _ _ => rfl
  rw [h,card_univ]
  exact Fintype.card_congr ⟨Subtype.val, fun r => ⟨r,rfl⟩, fun _ => rfl, fun _ => rfl⟩

theorem plain_load (hw : 0 < w) (t : ℕ) (ht : t ≤ (plain R hw).P.T) :
    (plain R hw).P.input.load t = ((Fintype.card R*w : ℕ) : ℚ) := by
  change t ≤ 0 at ht
  obtain rfl : t = 0 := by omega
  have h : (plain R hw).P.input.live 0 = univ := by
    ext j
    simp [Instance.live, Prefix.input, Instance.Active, plain]
  rw [Nat.cast_zero, Instance.load, h]
  change (∑ _ : R, (w : ℚ)) = _
  simp

theorem plain_blue (hw : 0 < w) : (plain R hw).P.blueLoad = 0 := by
  have h : (plain R hw).P.blues = ∅ := by
    ext i
    rw [Prefix.mem_blues, iff_false_intro (notMem_empty i), iff_false]
    exact fun h => (by decide : true ≠ false) h.2
  rw [Prefix.blueLoad_eq _ (plain_uniform R hw),h,card_empty,zero_mul]

theorem plain_peak [Fintype I] (hw : 0 < w) (S : Prefix I)
    (hs : S.input.peak ≤ ((Fintype.card R*w : ℕ) : ℚ)) :
    ((plain R hw).P.splice S).input.peak = ((Fintype.card R*w : ℕ) : ℚ) := by
  apply Prefix.splice_peak _ _ (plain_load R hw)
  intro t _
  rw [plain_blue, Nat.cast_zero, zero_add]
  exact (S.input.load_le_peak t).trans hs

theorem simple_peak [Fintype I] (hu : 0 < u) (ha : 0 < a) (S : Prefix I)
    (hs : S.input.peak ≤ ((2*u^2*(2*a) : ℕ) : ℚ)) :
    (tape hu ha (simple ha S)).input.peak = ((4*(2*u^2)*a : ℕ) : ℚ) := by
  apply peak
  rw [← block_card u] at hs
  rw [plain_peak _ _ S hs,block_card,show 2*u^2*(2*a) = 2*(2*u^2)*a by ring]

end DSA.Hardness.Grid
