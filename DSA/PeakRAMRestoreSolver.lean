/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMRestoreCorrect

@[expose] public section

namespace DSA.RAM.Peak.Restore
open Exact Exact.Term Block Machine.SweepTape
open scoped DSA.RAM.Block

/-! The integer DP and the inverse communicate through the actual
address stream. The reduction packet can use any label bijection. -/

variable {n m K d U a : ℕ} {X : Instance (Fin n)} {A : Projection n}
    {ε : ℚ}

theorem exponent_bound (hd : 0 < d) (hk : K ≤ Near.factor a d) :
    14*dim K ≤ Near.factor (2*a+6) d := by
  let R := Near.factor a d
  have hr : 1 ≤ R := Nat.pow_pos (by decide)
  have hs : K.size ≤ K := Nat.size_le.mpr Nat.lt_two_pow_self
  have ha : K+1 ≤ 2*R := (Nat.add_le_add hk hr).trans (by change R+R ≤ 2*R;omega)
  have hb : K.size+1 ≤ 2*R := (Nat.succ_le_succ hs).trans ha
  have h₁ : 1 ≤ d*(d.log2+1) := Nat.mul_pos hd (by omega)
  calc
    _ ≤ 14*(2*R*(2*R)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hb)
    _ ≤ 2^6*R^2 := by nlinarith
    _ ≤ _ := by
      unfold R Near.factor
      rw [← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by linarith)

def searchExponent := 2*(12*18350088194+1)+6
def searchTime (n d : ℕ) :=
  Order.integerConstant * 2^Near.factor searchExponent d * (n+1)*(n.size+1)^4

theorem search_bound (hd : 0 < d) (hm : m ≤ n)
    (hk : (2*K).log2 ≤ 18350088194*(4*d)*((4*d).log2+1)) :
    Order.integerTime m K ≤ searchTime n d :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (exponent_bound hd (Near.factor_le hd hk))))
    (Nat.succ_le_succ hm)) (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.size_le_size hm)) _)

def scaleLimit (n d : ℕ) := (radius n (degree d))^8

theorem short_width (n d : ℕ) :
    width n (degree d) (scaleLimit n d) ≤ 128*(n.size+(32768*d)^6+1) := by
  rw [scaleLimit,width,radius,← pow_mul,Nat.size_pow,degree,precision_eq,precision]
  omega

def prepared (A : Projection n) (hd : 0 < d) :=
  let Z := reduced A d hd
  let h := fun i => (Reduction.grid (degree d) (large hd)).round (A.Z.height i)
  (Order.ranked Z h 0).input

def backInput {p D : ℕ} (c : OffsetCode p D A) (ys : List ℤ) :=
  ([(n:ℤ),↑A.m,↑p,↑D,↑(reciprocal D)] ++
    (ys ++ (output (fun i => (A.owner i).val) ++ (output c.num ++ output c.den)))).toArray

variable [Nonempty (Fin n)]

def Combined (X : Instance (Fin n)) (ε : ℚ) (A : Projection n) (hd : 0 < d)
    (c : Encoding X d A) (U : ℕ) :=
  let Z := reduced A d hd
  let K := ⌈Z.peak⌉₊
  let I := prepared A hd
  let r := Order.optimize I A.m K
  Order.Optimal I Z K ∧ Order.integerTime A.m K ≤ searchTime n d ∧
  ∃ (y : Fin A.m → ℕ) (C : ℕ), result r = output y ∧
    Z.Optimal (fun i => (y i:ℝ)) C ∧ backInput c (result r) = input c y ∧
    Answer X ε d A y c U

theorem combined (he : 0 < ε) (h1 : ε ≤ 1) (hd : 1/ε ≤ d)
    (h : Reduction.PacketSpec (normalized X d) (Near.quarter d) A)
    (c : Encoding X d A) (hc : c.Fits U) :
    Combined X ε A (by exact_mod_cast (one_div_pos.mpr he).trans_le hd) c U := by
  have hd' : 0 < d := by exact_mod_cast (one_div_pos.mpr he).trans_le hd
  obtain ⟨hq,_⟩ := Near.quarter_le he hd
  obtain ⟨hi,_,hk,_⟩ := Reduction.rounded_size hq h.minimum h.peak
  rw [Near.accuracy_quarter] at hk
  let Z := reduced A d hd'
  let K := ⌈Z.peak⌉₊
  let I := prepared A hd'
  let r := Order.optimize I A.m K
  have hu : Order.Optimal I Z K := ranked_integer_ram hi
  obtain ⟨y,C,hy,hopt⟩ := hu.2.2.2.2.2.2
  have hr : result r = output y := hy
  refine ⟨hu,search_bound hd' h.count hk,y,C,hr,hopt,?_,solve he h1 hd h hopt c hc⟩
  change backInput c (result r) = _
  rw [hr,input_eq]
  rfl

theorem abbreviated (he : 0 < ε) (h1 : ε ≤ 1) (hd : 1/ε ≤ d)
    (h : Reduction.PacketSpec (normalized X d) (Near.quarter d) A) :
    let hd' : 0 < d := by exact_mod_cast (one_div_pos.mpr he).trans_le hd
    Combined X ε A hd' (shortCode X A hd') (scaleLimit n d) :=
  combined he h1 hd h _ (short_fits h (Near.quarter_le he hd).1
    (by exact_mod_cast (one_div_pos.mpr he).trans_le hd))

end DSA.RAM.Peak.Restore
