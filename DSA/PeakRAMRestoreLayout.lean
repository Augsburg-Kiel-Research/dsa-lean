/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMOrder
public import DSA.NearSearch
@[expose] public section

namespace DSA.RAM.Peak.Restore
open Exact Exact.Term Block Machine.SweepTape
open scoped DSA.RAM.Block

/-! Integer recovery with any valid compression, independent of how
its boxes are numbered and which valid internal packing they use. -/

open DSA.Reduction DSA.Parameters DSA.Near

variable {n m d D : ℕ} {X : Instance (Fin n)} {γ : Type} {Y : Instance γ}
    {ε δ : ℚ}

def projection (l : Box.Layout X (tau D) (small X D) Y) (id : Labels X D γ ≃ Fin m) :
    Projection n := ⟨m,Parameters.Trial.relabel (objects X D Y) id.symm,id ∘ host l,offset l⟩

theorem packet [Nonempty (Fin n)] [Fintype γ] (hδ : 0 < δ)
    (hp : X.peak = 1) (hc : Box.Compressed X (tau (Sweep.D (δ/8))) (small X (Sweep.D (δ/8))) Y)
    (l : Box.Layout X (tau (Sweep.D (δ/8))) (small X (Sweep.D (δ/8))) Y)
    (id : Labels X (Sweep.D (δ/8)) γ ≃ Fin m) :
    PacketSpec X δ (projection l id) := by
  let e := id.symm
  have he := Fintype.card_congr e
  rw [Fintype.card_fin] at he
  have hd := precision_large hδ
  refine ⟨?_,?_,?_,?_,Parameters.Trial.expansion_relabel (expansion l hd) e,?_⟩
  · obtain ⟨i⟩ := ‹Nonempty (Fin n)›
    exact Nat.zero_lt_of_lt (id (host l i)).isLt
  · exact he.le.trans ((cardinality hc).trans (Fintype.card_fin n).le)
  · exact fun i => Reduction.minimum hc hd (e i)
  · exact (relabel_peak _ e).trans (Reduction.peak hc hp.le)
  intro H hf
  obtain ⟨C,y,hy,hu⟩ := normalized_optimum hδ hp hc
  exact ⟨y ∘ e,(relabel_fits e hy).mono (hu H hf)⟩

def degree (d : ℕ) := Sweep.D (quarter d / 8)
def multiplier (X : Instance (Fin n)) (d : ℕ) := ⌈(Near.compact X d).peak⌉₊
def normalized (X : Instance (Fin n)) [Nonempty (Fin n)] (d : ℕ) :=
  inPeakUnits (Near.compact X d)

theorem large (hd : 0 < d) : 1024 ≤ degree d := by
  rw [degree,precision_eq]
  exact Peak.large hd

def value (P D y : ℕ) (u : ℚ) : ℚ := P*(recoverFactor D*y + u)
def address (P D y : ℕ) (u : ℚ) := ⌊value P D y u⌋₊

def bottoms (P D : ℕ) (A : Projection n) (y : Fin A.m → ℕ) (i : Fin n) :=
  address P D (y (A.owner i)) (A.offset i)

variable [Nonempty (Fin n)] {A : Projection n} {C : ℝ} {y : Fin A.m → ℕ}

omit [Nonempty (Fin n)] in
theorem expanded (X : Instance (Fin n)) (d : ℕ) (A : Projection n) (y : Fin A.m → ℕ) :
    (fun i => (value (multiplier X d) (degree d) (y (A.owner i)) (A.offset i) : ℝ)) =
    (fun i => ((Near.compact X d).peak:ℝ) * realExpansion A (degree d) (fun j => (y j:ℝ)) i) := by
  funext i
  simp only [value,multiplier,← integer_peak (compact_integral X d),realExpansion,
    Rat.cast_mul,Rat.cast_add,Rat.cast_natCast]

theorem dyadic (he : 0 < ε) (h1 : ε ≤ 1) (hd : 1/ε ≤ d)
    (h : PacketSpec (normalized X d) (quarter d) A)
    (hy : ((grid (degree d) (large (by exact_mod_cast (one_div_pos.mpr he).trans_le hd))).rounded A.Z).Optimal
      (fun i => (y i:ℝ)) C) :
    let b := bottoms (multiplier X d) (degree d) A y
    (∀ i, b i ≤ 64*n^2*d) ∧ ∃ H, X.Approx (1+ε) (fun i => (Near.step X d:ℝ)*b i) H := by
  have hd' : 0 < d := by exact_mod_cast (one_div_pos.mpr he).trans_le hd
  obtain ⟨hq,hq'⟩ := quarter_le he hd
  have ha := h.transfer hq (a := 1) zero_le_one (C := C) (y := fun i => (y i:ℝ))
    ⟨hy.1,fun T hf => by rw [one_mul];exact hy.2 T hf⟩
  rw [one_mul] at ha
  have hc := original_units ha
  rw [← degree] at hc
  rw [← expanded X d A y] at hc
  let b := bottoms (multiplier X d) (degree d) A y
  let H := ((Near.compact X d).peak:ℝ) * (recoverFactor (degree d) * C)
  have hc' : (Near.compact X d).Approx (1+(ε:ℝ)/4) (fun i => (b i:ℝ)) H := by
    refine ⟨?_,?_⟩
    · have eq (i : Fin n) :
          ⌊(value (multiplier X d) (degree d) (y (A.owner i)) (A.offset i):ℝ)⌋₊ = b i := by
        have h₀ := hc.1.bottom i
        apply (Nat.floor_eq_iff h₀).mpr
        exact ⟨by exact_mod_cast (Nat.floor_le (Rat.cast_nonneg.mp h₀)),
          by exact_mod_cast (Nat.lt_floor_add_one (value (multiplier X d) (degree d)
            (y (A.owner i)) (A.offset i)))⟩
      simpa only [eq] using (compact_integral X d).floor_fits hc.1
    intro T hf
    exact (hc.2 T hf).trans (mul_le_mul_of_nonneg_right
      (add_le_add_right (by exact_mod_cast hq') _) hf.choose_spec.nonneg)
  refine ⟨?_,_,restore_approx he h1 hd hc'⟩
  intro i
  have he' : (0:ℝ) < ε := by exact_mod_cast he
  have h1' : (ε:ℝ) ≤ 1 := by exact_mod_cast h1
  have hz : (b i:ℝ) ≤ H := (le_add_of_nonneg_right
    ((Near.compact X d).height_pos i).le).trans (hc'.1.top i)
  have heq : (b i:ℝ) ≤ 64*(n:ℝ)^2*d := by
    apply (hz.trans (hc'.2 _ (Near.compact X d).stacking)).trans
    apply (mul_le_mul (show 1+(ε:ℝ)/4 ≤ 2 by linarith) (compact_mass X hd')
      ((Near.compact X d).mass_nonneg _) (by norm_num)).trans
    exact le_of_eq (by ring)
  exact_mod_cast heq

end DSA.RAM.Peak.Restore
