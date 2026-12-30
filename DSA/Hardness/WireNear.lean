/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireArity
public import DSA.Hardness.WireRates
public import DSA.Hardness.BitGeneralNear

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-!
## The additional size estimate for peak and height bounds

The main approximation lower bound needs only polynomial growth.
Sharper exponents in terms of peak, or of a fixed height cap,
use the separate hypothesis below.
-/

def Near (f : CNF ℕ → CNF ℕ) (q : ℕ) :=
  ∃ E : ℕ, ∀ φ : CNF ℕ, (f φ).length ≤ E * inputSize φ * (Nat.clog 2 (inputSize φ))^q

variable {f : CNF ℕ → CNF ℕ} {L p q : ℕ} {b : ℚ}

theorem Near.count (h : Near f q) :
    ∃ B : ℕ, ∀ φ : CNF ℕ, ClauseInput.count (f φ) ≤
      B * inputSize φ * (Nat.clog 2 (inputSize φ))^q := by
  obtain ⟨E,he⟩ := h
  refine ⟨(E+1)*incidence,fun φ => ?_⟩
  have two : 2 ≤ inputSize φ := le_max_left _ _
  have bound : 0 < inputSize φ * (Nat.clog 2 (inputSize φ))^q :=
    Nat.mul_pos (by omega) (Nat.pow_pos (Nat.clog_pos (by decide) two))
  have large := he φ
  have hb : (f φ).length+1 ≤ (E+1)*inputSize φ*(Nat.clog 2 (inputSize φ))^q := by
    rw [Nat.succ_mul,Nat.add_mul]
    omega
  exact ((count_bounds _).2.trans (Nat.mul_le_mul_right _ hb)).trans_eq (by ring)

theorem Near.peak (h : Near f q) (C : ℕ) :
    ∃ B : ℕ, 0 < B ∧ ∀ φ : CNF ℕ, (reduce f C φ).2.1 ^ 1 ≤
      B * inputSize φ * (Nat.clog 2 (inputSize φ))^(q+1) := by
  obtain ⟨E,he⟩ := h
  let c := 63*((E+1)*incidence)
  refine ⟨1680*c*(Nat.clog 2 c+1+q)+1,Nat.succ_pos _,fun φ => ?_⟩
  rw [pow_one]
  exact (ClauseInput.near_linear (le_max_left 2 _) (he φ)).2.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _)))

theorem Near.arity (near : Near f q) (h : GapMap f L p b)
    (t : ℕ) {A : Set Query} (sep : SeparatesOn (few t) A) :
    let n := Odd.copies t b
    let C := Odd.factorD t b
    ∃ B : ℕ, 0 < B ∧ ∀ φ : CNF ℕ, (Odd.query t n C (f φ)).1 ^ (t+2) ≤
      B * inputSize φ * (Nat.clog 2 (inputSize φ))^q := by
  intro n C
  obtain ⟨E,he⟩ := near.count
  let c := C^(t+2)*ArityPadding.factor t*n
  refine ⟨c*E+1,Nat.succ_pos _,fun φ => ?_⟩
  calc
    _ ≤ _ := (Odd.correct h t sep φ).2
    _ = c*ClauseInput.count (f φ) := (Nat.mul_assoc _ n _).symm
    _ ≤ c*(E*inputSize φ*(Nat.clog 2 (inputSize φ))^q) := Nat.mul_le_mul_left c (he φ)
    _ = c*E*inputSize φ*(Nat.clog 2 (inputSize φ))^q := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))

/-- The measure is the denominator or the peak, according to the
conclusion desired. The input family can be any of the height promises. -/
def ImageBound (sep : Set Query → Prop) (ν : Query → ℕ) (n q : ℕ) : Prop :=
  ∃ r : CNF ℕ → Query, ComputableInPolyTime r encCNF encQuery ∧
    ∀ A : Set Query, sep A → (∀ φ, φ ∈ SAT ↔ r φ ∈ A) ∧
      ∃ B : ℕ, 0 < B ∧ ∀ φ, (ν (r φ))^n ≤ B*inputSize φ*(Nat.clog 2 (inputSize φ))^q

theorem Near.peak_image (near : Near f q) (h : GapMap f L p b) :
    ImageBound Separates (fun x => x.2.1) 1 (q+1) :=
  ⟨_,poly_reduce (multiplier L p b) h.time,fun _ sep =>
    ⟨fun φ => (reduction h sep φ).2.1,near.peak _⟩⟩

theorem Near.arity_image (near : Near f q) (h : GapMap f L p b) (t : ℕ) :
    ImageBound (SeparatesOn (few t)) Prod.fst (t+2) q :=
  ⟨_,(Odd.poly_query t (Odd.copies t b) (Odd.factorD t b)).comp h.time,
    fun _ sep => ⟨fun φ => (Odd.correct h t sep φ).1,near.arity h t sep⟩⟩

open Filter Asymptotics
namespace ImageBound
variable {sep : Set Query → Prop} {ν : Query → ℕ} {n : ℕ} (image : ImageBound sep ν n q)
    {α : Type} {out : α ↪ List Bool} {solve : Query → α} (test : TestsFor sep out solve)
    (hn : 0 < n) {a : ℝ} {u : ℕ → ℝ}
include image test hn

theorem sh (hyp : TimeTransfer.SH sourceTime) (ha : 0 ≤ a) (lt : a < n)
    (hu : u =O[atTop] TimeTransfer.power a) :
    ¬ Bit.Exp solve encQuery out (u ∘ ν) := by
  intro time
  obtain ⟨r,hr,good⟩ := image
  obtain ⟨test,ht,sep⟩ := test
  obtain ⟨he,K,hK,hs⟩ := good _ sep
  exact Bit.near_sh hr time ht he hs hK hn ha lt hu hyp

theorem log (hyp : TimeTransfer.LogHard sourceTime a) (ha : 0 ≤ a)
    (hu : u =o[atTop] (fun d : ℕ => (d : ℝ)^n / (TimeTransfer.lg d)^((q : ℝ)+a))) :
    ¬ Bit.Exp solve encQuery out (u ∘ ν) := by
  intro time
  obtain ⟨r,hr,good⟩ := image
  obtain ⟨test,ht,sep⟩ := test
  obtain ⟨he,K,hK,hs⟩ := good _ sep
  exact Bit.near_log hr time ht he hs hK hn ha hu hyp

end ImageBound
end DSA.Hardness.Wire
