/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveAddresses

/-!
# Fractional transfers and the comparison budget

The path from the root to a node determines one vector per source label.
A request uses that vector at every slot, including when its second label
changes the amount to be retained in a descendant. The cell bound counts
only the released address widths. The overflow bound combines transfers
with row and period losses, failed cell assignments and both band losses.
-/

@[expose] public section

namespace DSA.Reserve

open Finset

variable {K X T I : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {D : ℕ} [Fintype X]

/-- A cell is eligible if wide enough for all requests with this threshold. -/
def eligible (limit : Fin D → K) (width : X → K) (u : Fin D) (x : X) :=
  limit u ≤ width x

omit [Field K] [IsStrictOrderedRing K] [Fintype X] in
theorem nested_of_antitone {limit : Fin D → K} (width : X → K) (hl : Antitone limit) :
    Nested (eligible limit width) :=
  fun _ _ h _ hx => (hl h).trans hx

/-- At each node (identified by its path) the assignment uses D common
vectors independent of the requests, the child and the time slot. -/
def fractions (first : Fin D) (e : K) (path : List (Step K X D)) :=
  share (enter e (seed first e) path)

variable {first : Fin D} {e : K} {path : List (Step K X D)}

/-- The size test for the actual request follows from eligibility. -/
theorem valid_fractions {limit : Fin D → K} {width : X → K}
    (hl : Antitone limit) (he : 0 < e)
    (hc : Chain (eligible limit width) e (initial first) path)
    (u : Fin D) {height β : K} (hb : 0 ≤ β) (hh : height ≤ β * limit u) :
    (∀ x, 0 ≤ fractions first e path u x) ∧
    (∑ x, fractions first e path u x) = 1 ∧
    (∀ x, 0 < fractions first e path u (some x) → height ≤ β * width x) := by
  obtain ⟨hn,hs,hsupp⟩ := hc.distributions (start first he.le) he
    (nested_of_antitone width hl) u
  refine ⟨hn,hs,fun x hx => hh.trans (mul_le_mul_of_nonneg_left ?_ hb)⟩
  by_contra hn
  exact hx.ne' (hsupp x hn)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Charging each request individually is equivalent to using the sum of
active heights for the group. -/
theorem charge_grouped [Fintype I] (H : Inventory K X D) (label : I → Fin D)
    (height : I → K) (x : Option X) :
    charge H (classMass label height) x =
      ∑ i, height i * share H (label i) x := by
  simp only [charge, classMass, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [ite_mul]

omit [IsStrictOrderedRing K] in
/-- Identify the contribution of the requests at a chosen node on a path.
The rest of the path may depend on the slot. -/
theorem cost_node [Fintype I] (first : Fin D) (e : K) (x : Option X)
    (pre post : List (Step K X D)) (s : Step K X D)
    (d : Demands K D) (label : I → Fin D) (height : I → K)
    (hd : d pre.length = classMass label height) :
    cost e x (seed first e) (pre ++ s :: post) d =
      cost e x (seed first e) pre d +
        ((∑ i, height i * fractions first e pre (label i) x) +
          cost e x (enter e (seed first e) (pre ++ [s])) post
            (fun i => d (i+1 + pre.length))) := by
  rw [cost_append, cost, zero_add, hd, charge_grouped]
  simp [fractions, enter]

namespace Sample

variable [Fintype T] [Nonempty T] {allowed : Fin D → X → Prop}
  {samples : List (Sample K X T D × T)}

/-- Group charges reconstructed from the measured heights. -/
def allocated (first : Fin D) (e : K) (samples : List (Sample K X T D × T))
    (x : Option X) :=
  cost e x (seed first e) (samples.map fun bt => bt.1.step) (traceDemand samples)

/-- At a real cell the home requests and the transfers fit simultaneously
whenever the home requests avoid the released parts. -/
theorem Run.cell (he : 0 < e) (hm : Nested allowed)
    (hr : Run allowed e (initial first) samples)
    (x : X) {home width : K}
    (ha : home + supplied e (some x) (samples.map fun bt => bt.1.step) ≤ width) :
    home + allocated first e samples (some x) ≤ width :=
  (add_le_add le_rfl ((hr.chain he.le).cell_bound he hm x (trace_fits samples))).trans ha

theorem Run.overflow (hf : first.val = 0)
    {S : K} (hS : (D : K) + 2 ≤ S) {p : ℕ} (hp : 1 ≤ p) (hlen : samples.length ≤ p)
    (hr : Run allowed ((1/S) ^ 4) (initial first) samples) (hm : Nested allowed) :
    allocated first ((1/S) ^ 4) samples none ≤ 2 / ((D : K) + 1) + 3 * (p : K) * (1/S) := by
  have hs : 0 < S := lt_of_lt_of_le (by positivity) hS
  have he : 0 ≤ (1/S) ^ 4 := by positivity
  exact (hr.chain he).overflow_bound hf hS hp (by simpa using hlen) hm (trace_fits samples)

end Sample

/-- Error arithmetic with the stronger conditional band estimate. -/
theorem loss_budget {p S D : K} (hp : 1 ≤ p) (hd : 1 ≤ D)
    (hs : 9 * p * D ≤ S) {β : K} (hb : β ≤ 1/S) :
    let a := 1/S
    2*a + 2*β + (6/(D+1) + a) + p*a^2 + (2/(D+1) + 3*p*a) ≤ 9/D := by
  have hp₀ : 0 < p := by linarith
  have hd₀ : 0 < D := by linarith
  have hs₁ : 1 ≤ S := by nlinarith [mul_le_mul_of_nonneg_left hd hp₀.le]
  have hs₀ : 0 < S := by linarith
  have ha : 0 ≤ 1/S := by positivity
  have ha₁ : 1/S ≤ 1 := (div_le_iff₀ hs₀).mpr (by simpa)
  have ha₂ := mul_le_mul_of_nonneg_right ha₁ ha
  have ha₃ := mul_le_mul_of_nonneg_right hp ha
  have hsmall : 9*p*(1/S) ≤ 1/D := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hs₀ hd₀, one_mul]
    exact hs
  have big : 8/(D+1) ≤ 8/D :=
    div_le_div_of_nonneg_left (by positivity) hd₀ (by simp)
  have hfrac : 6/(D+1) + 2/(D+1) = 8/(D+1) := by ring
  have hfrac' : 8/D + 1/D = 9/D := by ring
  dsimp only
  linarith [mul_le_mul_of_nonneg_left ha₂ hp₀.le]

/-- Comparison for a slot. The hypotheses on boundary losses, the own-draw
deviation, failed cell assignments and imposed bands are kept separate from
the local sampling tests. The resulting 9/D is stronger than the 36/D
needed in the subsequent rounding step. -/
theorem Sample.Run.comparison {A : Type*} [Fintype A] [Fintype I] [DecidableEq I]
    [Fintype T] [Nonempty T]
    {first : Fin D} (hf : first.val = 0)
    {allowed : Fin D → X → Prop} (hm : Nested allowed)
    {p : ℕ} (hp : 1 ≤ p) {S : K} (hS : 9 * (p : K) * D ≤ S)
    {samples : List (Sample K X T D × T)} (hlen : samples.length ≤ p)
    (hr : Sample.Run allowed ((1/S) ^ 4) (initial first) samples)
    {w : A → K} {last : A → Point D}
    (hist : History w (fun _ => Point.available first) samples last)
    (hw : ∀ a, 0 ≤ w a) (h₁ : ∑ a, w a ≤ 1)
    (threshold : I → Fin D) (height : I → K) (owner : A → Option I)
    (hn : ∀ i, 0 ≤ height i)
    (hc : ∀ i, height i ≤ ∑ a, if owner a = some i then w a else 0)
    (hl : ∀ i, ∃ left right state, samples = left ++ right ∧ History w state right last ∧
      ∀ a, owner a = some i → threshold i ≤ (state a).level)
    {β boundary failed own imposed : K} (hb : β ≤ 1/S)
    (hboundary : boundary ≤ 2 * (1/S)) (hfailed : failed ≤ 2*β)
    (hdeviation : own ≤ (∑ i, rate (threshold i) * height i) + 1/S)
    (himposed : imposed ≤ (p : K) * (1/S)^2) :
    boundary + failed + own + imposed + Sample.allocated first ((1/S)^4) samples none ≤
      9 / (D : K) := by
  have hp' : (1 : K) ≤ p := by exact_mod_cast hp
  have hd : (1 : K) ≤ D := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.zero_lt_of_lt first.isLt)
  have hS' : (D : K) + 2 ≤ S := by
    nlinarith [mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg (α := K) D)]
  have hpS : (p : K) ≤ S := by
    nlinarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := K) p)]
  have hlen' : (samples.length : K) ≤ S := (Nat.cast_le.mpr hlen).trans hpS
  have hband := hist.band hf hw h₁ (by linarith : (D : K) + 1 ≤ S)
    hlen' hr threshold height owner hn hc hl
  have hgap := hr.overflow hf hS' hp hlen hm
  exact (add_le_add (add_le_add (add_le_add (add_le_add hboundary hfailed)
    (hdeviation.trans (add_le_add hband le_rfl))) himposed) hgap).trans
      (loss_budget hp' hd hS hb)

end DSA.Reserve
