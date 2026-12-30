/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinGridCount
public import DSA.JoinComparison

@[expose] public section

/-!
# Persistent pairs and triples

The initial and final partitions force a distinct unused address-time
pair for each triple. Subtract the occupied addresses before comparing
with the real optimum, so that fractional heights of the strip are
allowed in the statement.
-/

namespace DSA.Join.Grid
open Finset

variable {a b : ℕ}

theorem load (ha : 3 ∣ a) (hb : 2 ∣ b) {t : ℕ} (ht : t < a+b) :
    (joined a b).load t = (↑(a*b:ℕ) : ℚ) := by
  refine le_antisymm (((joined a b).load_le_peak _).trans_eq (peaks a b).2.1) ?_
  let p := token ha hb t
  let V := (joined a b).live t
  have hm (c : Cell a b) : (p c).1 ∈ V := by
    obtain ⟨hl,hu,_⟩ := token_valid ha hb t ht c
    exact (joined a b).mem_live.mpr ((active _ _).mpr ⟨hl,hu⟩)
  have he (j : Job a b) : ∑ _c ∈ univ.filter (fun c => (p c).1 = j), (1:ℚ) ≤
      (joined a b).height j := by
    have hc := card_le_card_of_injOn (s := univ.filter (fun c => (p c).1 = j))
      (t := range (width j)) (fun c => (p c).2)
      (by
        intro c h
        change (p c).2 ∈ range (width j)
        change c ∈ univ.filter (fun c => (p c).1 = j) at h
        rw [mem_range,← (mem_filter.mp h).2]
        exact (token_valid ha hb t ht c).2.2)
      (by
        intro c h d g h'
        exact token_injective ha hb t (Prod.ext
          ((mem_filter.mp h).2.trans (mem_filter.mp g).2.symm) h'))
    rw [card_range] at hc
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr hc
  change _ ≤ ∑ j ∈ V, (joined a b).height j
  apply le_trans _ (sum_le_sum (fun j (_ : j ∈ V) => he j))
  rw [sum_fiberwise_of_maps_to (g := fun c => (p c).1) (fun c _ => hm c)]
  simp [Cell,Fintype.card_prod]

theorem lower (ha : 3 ∣ a) (hb : 2 ∣ b) (hpos : 0 < a+b) :
    (a:ℝ)*b / (3*(a+b:ℝ)) ≤ opt (joined a b) - opt (original a b) := by
  obtain ⟨y,hy⟩ := opt_feasible (joined a b)
  have h := (floor hy).count ha hb
  have hc : (a+b:ℝ)*(a*b) + (↑(a/3:ℕ) : ℝ)*b ≤
      (a+b:ℝ) * (⌊opt (joined a b)⌋₊:ℝ) := by exact_mod_cast h
  have he : (3:ℝ)*(↑(a/3:ℕ) : ℝ) = a := by exact_mod_cast Nat.mul_div_cancel' ha
  have hp : (0:ℝ) < a+b := by exact_mod_cast hpos
  have hf := hc.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hy.nonneg) hp.le)
  rw [(peaks a b).2.2,Nat.cast_mul,div_le_iff₀ (by positivity)]
  linarith [congrArg (· * (b:ℝ)) he]

theorem persistent_pairs_and_triples (ha : 3 ∣ a) (hb : 2 ∣ b) (ha' : 0 < a) (hb' : 0 < b) :
    Formed (original a b) (joined a b) joinTag ∧
    (original a b).peak = (a:ℚ)*b ∧ (joined a b).peak = (a:ℚ)*b ∧
    opt (original a b) = (a:ℝ)*b ∧
    (a:ℝ)*b / (3*(a+b:ℝ)) ≤ opt (joined a b) - opt (original a b) ∧
    ∃ f : Cell a b → Fin (min a b),
      Queue.Compatible (joined a b) (classify f) ∧
      Queue.Compatible (original a b) (classify f ∘ joinTag) := by
  obtain ⟨hu,hv,hw⟩ := peaks a b
  push_cast at hu hv hw
  exact ⟨formed a b,hu,hv,hw,lower ha hb (by omega),queue_count a b⟩

theorem square {q : ℕ} (hq : 0 < q) (h : 6 ∣ q) :
    (joined q q).peak = (q:ℚ)^2 ∧ opt (original q q) = (q:ℝ)^2 ∧
      (q:ℝ)/6 ≤ opt (joined q q) - opt (original q q) := by
  obtain ⟨_,_,hv,hw,hl,_⟩ := persistent_pairs_and_triples
    (show 3 ∣ q from dvd_trans (by decide : 3 ∣ 6) h)
    (show 2 ∣ q from dvd_trans (by decide : 2 ∣ 6) h) hq hq
  rw [pow_two,pow_two]
  refine ⟨hv,hw,le_trans (le_of_eq ?_) hl⟩
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  field_simp
  ring

theorem scaled_square {q : ℕ} (hq : 0 < q) (h : 6 ∣ q) {u : ℚ} (hu : 0 < u) :
    ((joined q q).scale u hu).peak = u * (q:ℚ)^2 ∧
      opt ((original q q).scale u hu) = (u:ℝ) * (q:ℝ)^2 ∧
      (u:ℝ)*q/6 ≤ opt ((joined q q).scale u hu) - opt ((original q q).scale u hu) := by
  obtain ⟨hp,hv,hl⟩ := square hq h
  rw [Instance.scale_peak,hp,scaled_opt,scaled_opt,hv,← mul_sub,mul_div_assoc]
  rw [hv] at hl
  exact ⟨rfl,rfl,mul_le_mul_of_nonneg_left hl (Rat.cast_nonneg.mpr hu.le)⟩

end DSA.Join.Grid
