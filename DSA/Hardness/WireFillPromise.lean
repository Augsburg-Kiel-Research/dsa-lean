/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireFillTime
public import DSA.Hardness.WireRestricted
public import DSA.Hardness.HeightsReduction

@[expose] public section

/-!
# Constant load and size restrictions on printed instances

One full slot needs no extra jobs. This gives a quadratic bound on
the total number of jobs in terms of peak, including the original list.
The only new height is one.
-/

namespace DSA.Hardness.Wire
open Finset Triples Cslib.Complexity Cslib.Logic.PL

variable {J : Type} [Fintype J] {P : Prefix J} {s : List Job} {K d : ℕ}

theorem Prints.fill_square (h : Prints (job P) s) (sz : SizeBound P K) :
    (Wire.fill K (P.T+1) s).length ≤ K^2 := by
  obtain ⟨t,ht,full⟩ := P.peak_at_slot
  have top := full.symm.trans sz.peak
  rw [P.load_nat,Nat.cast_inj] at top
  have zero : P.extraCount K t = 0 := by rw [Prefix.extraCount,top,Nat.sub_self]
  have mem : t ∈ Finset.range (P.T+1) := mem_range.mpr (Nat.lt_succ_of_le ht)
  rw [h.fill_length,h.length_eq,P.extra_card,← add_sum_erase _ _ mem,zero,zero_add]
  have le (i : ℕ) : P.extraCount K i ≤ K := Nat.sub_le _ _
  apply (Nat.add_le_add sz.jobs (sum_le_sum (g := fun _ => K) (fun i _ => le i))).trans
  rw [sum_const,card_erase_of_mem mem,card_range,smul_eq_mul,Nat.add_sub_cancel,
    Nat.add_comm,← Nat.succ_mul,sq]
  exact Nat.mul_le_mul_right _ sz.horizon

theorem Prints.fill_palette (h : Prints (job P) s) (K : ℕ) :
    Wire.palette (Wire.fill K (P.T+1) s) ⊆ insert 1 P.heights := by
  rw [(h.fill K).palette]
  intro a ha
  obtain ⟨i|i,rfl⟩ := Prefix.mem_heights.mp ha
  · exact mem_insert_of_mem (Prefix.mem_heights.mpr ⟨i,rfl⟩)
  · exact mem_insert_self _ _

namespace Fill
open ClauseInput (output count peak dimensions)

/-- A finite interval of constant load, with no jobs outside it. -/
structure Valid (x : Query) : Prop where
  proper : Proper x.2.2
  positive : 0 < x.1
  low : 2 ≤ x.2.1
  bounded : x.2.1 ≤ 2^x.1
  peak : (read x.2.2 proper).peak = x.2.1
  length : x.2.2.length ≤ x.2.1^2
  fields : ∀ i, (x.2.2.get i).2.1 ≤ x.2.1 ∧ (x.2.2.get i).2.2 ≤ x.2.1
  uniform : ∃ N : ℕ, 0 < N ∧ N ≤ x.2.1 ∧ (∀ i, (x.2.2.get i).2.1 ≤ N) ∧
    ∀ t : ℚ, 0 ≤ t → t < N → (read x.2.2 proper).load t = x.2.1
  distinct : (palette x.2.2).card ≤ 5*Nat.clog 2 x.2.1+11
  largest : ∀ v ∈ palette x.2.2, v*Nat.clog 2 x.2.1 ≤ 39*x.2.1

theorem valid_of_prints (h : Prints (job P) s) (sz : SizeBound P K)
    (hd : 0 < d) (hk : K ≤ 2^d) (hc : P.heights.card ≤ 5*Nat.clog 2 K+10)
    (hm : ∀ v ∈ P.heights, v*Nat.clog 2 K ≤ 39*K) :
    Valid (d,K,Wire.fill K (P.T+1) s) := by
  have hf := h.fill K
  have pal := h.fill_palette K
  obtain ⟨e,he⟩ := hf.index
  refine ⟨hf.proper,hd,sz.low,hk,h.fill_peak sz.peak hf.proper,h.fill_square sz,?_,
    ⟨P.T+1,Nat.succ_pos _,sz.horizon,?_,fun _ l u => h.fill_load sz.peak hf.proper l u⟩,?_,?_⟩
  · intro i
    change ((Wire.fill K (P.T+1) s).get i).2.1 ≤ K ∧ ((Wire.fill K (P.T+1) s).get i).2.2 ≤ K
    rw [he]
    have top := (P.fill K).input.height_le_peak (e i)
    rw [P.fill_peak _ sz.peak,(P.fill K).integral,Nat.cast_le] at top
    exact ⟨((P.fill K).endBy _).trans sz.horizon,top⟩
  · intro i
    change ((Wire.fill K (P.T+1) s).get i).2.1 ≤ P.T+1
    rw [he]
    exact (P.fill K).endBy _
  · change (palette (Wire.fill K (P.T+1) s)).card ≤ 5*Nat.clog 2 K+11
    exact (card_le_card pal).trans ((card_insert_le _ _).trans (by omega))
  · intro v hv
    rcases mem_insert.mp (pal hv) with rfl | old
    · have h : Nat.clog 2 K ≤ K := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
      change 1*Nat.clog 2 K ≤ 39*K
      omega
    · exact hm v old

theorem valid_scale {m q ℓ L z : ℕ} (p : Prefix.Scale m ℓ L z K)
    (v W : Fin 3 → Fin m → Fin q) (h : Prints (job (p.reduction v W)) s)
    (sz : SizeBound (p.reduction v W) K) (hd : 0 < d) (hk : K ≤ 2^d) :
    Valid (d,K,Wire.fill K ((p.reduction v W).T+1) s) := by
  have b := p.logarithmic v W
  refine valid_of_prints h sz hd hk b.1 (fun a ha => ?_)
  exact (Nat.mul_le_mul_right _ ((p.maximum v W).2 ha)).trans b.2.2.2

theorem valid_basic {M V : ℕ} (F : Formula M V) (hM : 0 < M)
    (h : Prints (job (Basic.output F hM)) s) (hd : 0 < d) (hk : Basic.peak M ≤ 2^d) :
    Valid (d,Basic.peak M,Wire.fill (Basic.peak M) ((Basic.output F hM).T+1) s) := by
  have sz := Basic.dimensions F hM
  unfold Basic.Dimensions Basic.output at sz
  unfold Basic.output at h ⊢
  exact valid_scale (Basic.scale hM) _ _ h sz hd hk

theorem schedule_valid (φ : CNF ℕ) (hd : 0 < d) (hk : peak φ ≤ 2^d) :
    Valid (d,peak φ,schedule φ) := by
  have h := Wire.schedule_correct φ
  simp only [schedule,slots_eq,ClauseInput.output,ClauseInput.peak] at h hk ⊢
  exact valid_basic (M := count φ) (s := Wire.schedule φ)
    (ClauseInput.source φ) (ClauseInput.count_bounds φ).1 h hd hk

theorem feasible (φ : CNF ℕ) (hs : Proper (schedule φ)) (H : ℝ) :
    (read _ hs).Feasible H ↔ (output φ).input.Feasible H :=
  ((schedule_correct φ).feasible hs H).trans
    ((output φ).fill_feasible_iff _ (dimensions φ).peak H)

def Separates (A : Set Query) : Prop :=
  ∀ x : Query, ∀ h : Valid x,
    ((read x.2.2 h.proper).Feasible x.2.1 → x ∈ A) ∧
    (x ∈ A → (read x.2.2 h.proper).Feasible ((1+1/(x.1 : ℝ))*x.2.1))

end Fill
end DSA.Hardness.Wire
