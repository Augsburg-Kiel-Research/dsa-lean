/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BitTime
public import DSA.Hardness.Recovery
public import DSA.Hardness.Parity
public import DSA.Hardness.OneCall
public import DSA.Hardness.WireResults
public import DSA.IntegerReduction
public import DSA.NearRAM
public import DSA.QueueTape
public import DSA.SmallMachine

/-!
# Proofs of Theorems 1–5 from Hexagon 2612.11505v1 and additional gap lemmas

This module imports only the proofs and their dependencies. The statement
module is compiled separately, so none of its placeholders are in scope.
-/

@[expose] public section

/- The binary encodings are adapted from IntBinary.lean and Rat.lean in
CSLib Frontier under Apache 2.0. Copyright (c) 2026 Samuel Schlesinger
and Christian Reitwiessner. The authors include Karn Seth. -/
namespace DSA.Palomar
open Cslib.Encoding

/-- Integers in binary sign-magnitude form: the bit `z < 0` followed by the binary digits of the
magnitude `z.natAbs`, least significant first. Zero is encoded as `[false]` only. -/
def encIntBin : ℤ ↪ List Bool :=
  ⟨fun z => decide (z < 0) :: encNat z.natAbs, fun z w h => by
    have sign := decide_eq_decide.mp (List.cons.inj h).1
    have mag := encNat.injective (List.cons.inj h).2
    cases z <;> cases w
    · exact congrArg Int.ofNat mag
    · exact ((not_lt_of_ge (Int.natCast_nonneg _)) (sign.mpr (Int.negSucc_lt_zero _))).elim
    · exact ((not_lt_of_ge (Int.natCast_nonneg _)) (sign.mp (Int.negSucc_lt_zero _))).elim
    · exact congrArg Int.negSucc (Nat.succ.inj mag)⟩

/-- Binary encoding of rational numerator-denominator pairs `(q.num, q.den)`. -/
abbrev encRatData : ℤ × ℕ ↪ List Bool :=
  encProd encIntBin encNat

/-- Binary encoding of rational numbers `ℚ` as `(q.num, q.den)`. -/
def encRat : ℚ ↪ List Bool where
  toFun q := encRatData (q.num, q.den)
  inj' _ _ h :=
    Rat.ext (congrArg Prod.fst (encRatData.injective h))
      (congrArg Prod.snd (encRatData.injective h))

/-!
# Binary inputs and outputs

The tape starts with an accuracy, followed by a list of triples in input
order. A rational is encoded by a signed binary numerator and a positive
binary denominator in lowest terms. The output is one rational bottom per
input position. No optimum or comparison certificate is encoded.
-/

/-- The contents of a binary tape. -/
abbrev Tape := List Bool

/-- A request in the order start, stop, height. -/
abbrev Row := ℚ × ℚ × ℚ
/-- Accuracy followed by the ordered list of requests. -/
abbrev Data := ℚ × List Row

/-- Encode a single request as a framed triple. -/
def rowCode : Row ↪ Tape := encProd encRat (encProd encRat encRat)
/-- The accuracy and the entire list of requests, framed together. -/
def dataCode : Data ↪ Tape := encProd encRat (encList rowCode)
/-- Encode a list of rational addresses. -/
def outputCode : List ℚ ↪ Tape := encList encRat

variable {n : ℕ}

/-- Requests in the original order of their labels. -/
def rows (X : Instance (Fin n)) : List Row :=
  List.ofFn fun i => (X.start i, X.stop i, X.height i)

/-- The original binary input, without advice. -/
def input (ε : ℚ) (X : Instance (Fin n)) := dataCode (ε, rows X)
/-- One rational bottom for each label in the original order. -/
def output (y : Fin n → ℚ) := outputCode (List.ofFn y)

/-- The parameter used to state a running time on all tapes. A string
outside the input encoding receives the default parameter one. -/
noncomputable def parameter (w : Tape) : ℕ := by
  classical
  exact if h : ∃ p, dataCode p = w then Rounding.accuracy h.choose.1 else 1

end DSA.Palomar

namespace DSA.Palomar
open Turing.MultiTapeTM

/-- Theorem 1. A single deterministic machine, from its initial configuration on the
original input to its halting configuration with the requested placement.
The tape count, state space and time constants are fixed before the input. -/
theorem unrestricted :
    ∃ (a c b k : ℕ) (Q : Type) (_ : Finite Q) (tm : Turing.MultiTapeTM k Bool Q),
    ∀ {n : ℕ} (X : Instance (Fin n)) (ε : ℚ), 0 < ε → ε ≤ 1 →
    ∃ (y : Fin n → ℚ) (C : ℚ) (p : tm.RunPath (input ε X)),
      p.head = Turing.wordsCfg (input ε X) (some tm.q₀) (fun _ => []) [] ∧
      p.last = Turing.wordsCfg (input ε X) none (fun _ => []) (output y) ∧
      (let d := ⌈1 / ε⌉₊
       p.time ≤ b * (2 ^ (2 ^ (a * d * (d.log2+1))) * ((input ε X).length+1)^c)) ∧
      X.Fits (fun i => (y i : ℝ)) C ∧
      (∀ (v : Fin n → ℝ) (H : ℝ), X.Fits v H → (C : ℝ) ≤ (1+ε)*H) ∧
      ((∃ h, X.Integral h) → ∀ i, ∃ b : ℕ, y i = b) := DSA.unrestricted_run

end DSA.Palomar

namespace DSA.Palomar
open Cslib.Encoding Turing.MultiTapeTM

/-- A fixed deterministic binary machine computes a tape function. Its time and space
are polynomial in the parameter and the bit length of the entire encoded input,
including the supplied placement for a recovery machine. -/
def polynomialTape {α : Type} (f : α → Tape) (code : α ↪ Tape) (d : α → ℕ) : Prop :=
  ∃ c b : ℕ, let cost := fun x => c * (d x + 1) * (4 * d x + 4 + 2 * (code x).length)^b
    ComputableTidilyInTimeAndSpace f code encBits cost cost

/-- The construction receives the original input. Recovery also receives the list
of rational bottoms. Neither machine is given a unary accuracy parameter. -/
def efficient (f : Tape → Tape) (g : Tape × Tape → Tape) : Prop :=
  polynomialTape f encBits parameter ∧
  polynomialTape g (encProd encBits encBits) (parameter ∘ Prod.fst)

/-- Positive integer heights, integral peak, and explicit bounds on the peak's
binary length and on the number of different heights. -/
def sizeBounds (d : ℕ) {m : ℕ} (Z : Instance (Fin m)) : Prop :=
  (∃ h : Fin m → ℕ, Z.Integral h ∧ ∀ i, 0 < h i) ∧
  Z.peak = ↑⌈Z.peak⌉₊ ∧
  (2 * ⌈Z.peak⌉₊).log2 ≤ 18350088194 * d * (d.log2 + 1) ∧
  (Finset.univ.image Z.height).card ≤ 150323855360001 * d^2 * (d.log2 + 1)

/-- Theorem 2. A single integer instance suffices. Recovery multiplies the
approximation factor of any supplied rational placement by at most 1 + ε. -/
theorem integerReduction :
    ∃ (f : Tape → Tape) (g : Tape × Tape → Tape), efficient f g ∧
      ∀ {n : ℕ} [Nonempty (Fin n)] (X : Instance (Fin n)) {ε : ℚ}, 0 < ε → ε ≤ 1 →
      ∃ (m : ℕ) (Z : Instance (Fin m)), 0 < m ∧ m ≤ n ∧
        f (input ε X) = encList rowCode (rows Z) ∧ sizeBounds ⌈1 / ε⌉₊ Z ∧
        ∀ (a : ℝ), 0 ≤ a → ∀ (y : Fin m → ℚ) (C : ℝ),
          Z.Approx a (fun i => (y i : ℝ)) C →
          ∃ (z : Fin n → ℚ) (B : ℝ), g (input ε X, output y) = output z ∧
            X.Approx (a * (1 + ε)) (fun i => (z i : ℝ)) B := by
  obtain ⟨f, g, hf, hg, spec⟩ := DSA.reduction_on_tapes
  refine ⟨f, g, ⟨hf, hg⟩, ?_⟩
  intro n hn X ε hε h1
  obtain ⟨m, Z, hm, hmn, he, hi, hp, hl, hk, hr⟩ := spec X hε h1
  exact ⟨m, Z, hm, hmn, he, ⟨hi, hp, hl, hk⟩, hr⟩

end DSA.Palomar

namespace DSA.Palomar
open DSA.RAM DSA.RAM.Peak.Pipeline DSA.RAM.Peak.Pipeline.Bank

set_option exponentiation.threshold 512 in
/-- Theorem 3. A fixed serial RAM computes a placement in nearly linear bit time
for fixed accuracy. A shared signed exponent scales the integer output indices.
For integral heights, flooring these dyadic addresses also works. -/
theorem nearlyLinear :
    ∃ storage : Network, storage.size ≤ 512 ∧ storage.wired = true ∧ storage.emits = true ∧
    ∃ C A : ℕ, ∀ {n : ℕ} (X : Instance (Fin n)) {ε : ℚ}, 0 < ε → ε ≤ 1 →
      let I := endpoints X
      let J := Height.input X ε
      let L := inputLength I + inputLength J
      let d := ⌈1/ε⌉₊
      let T := C * 2^(2^(A*d*(d.log2+1))) * (L+1)*((L+1).log2+2)^306
      let r := storage.run I J T
      r.ok = true ∧ r.time ≤ T ∧ volume r.out ≤ r.time ∧
        (∀ k ≥ r.time, storage.run I J k = r) ∧
        ∃ (e : ℤ) (y : Fin n → ℕ) (H : ℝ), r.out = e :: Exact.output y ∧
          (∀ i, y i ≤ 64*n^2*d) ∧
          X.Approx (1+ε) (fun i => (2:ℝ)^e * y i) H ∧
          (∀ h, X.Integral h →
            X.Approx (1+ε) (fun i => (⌊(2:ℝ)^e * y i⌋₊ : ℝ)) H) := by
  exact ⟨storage, Network.node_count reductionProgram, storage_valid.1, storage_valid.2,
    DSA.ram_storage_allocation⟩

end DSA.Palomar

namespace DSA.Palomar
open Cslib.Encoding Turing.MultiTapeTM

/-- The queue identifier consists of a height and four natural numbers. -/
abbrev QueueId := ℚ × ℕ × ℕ × ℕ × ℕ

/-- Encode the reduced requests and the corresponding queue identifiers in
the same order. The first and third natural numbers use unary notation. -/
def queueCode : List Row × List QueueId ↪ Tape :=
  let unary : ℕ ↪ Tape := ⟨fun n => List.replicate n true,
    fun _ _ h => by simpa using congrArg List.length h⟩
  let key := encProd encRat (encProd unary (encProd encNat (encProd unary encNat)))
  encProd (encList rowCode) (encList key)

/-- A polynomial in the accuracy parameter alone bounding the number of queues. -/
def queueLimit (d : ℕ) : ℕ :=
  let k := 150323855360001 * (4*d)^2 * (4*d+1)
  let l := 18350088194 * (4*d) * (4*d+1)
  let p := 64 * k * d
  let u := 3 * (4*p+1)
  k * (p * ((u+1) * ((l+1) * (2 * (p*p*u)))))

/-- Theorem 4. Sorting each queue by start, breaking ties by end, makes both
endpoints nondecreasing. All requests in a queue have the same height. -/
theorem queueReduction :
    ∃ (f : Tape → Tape) (g : Tape × Tape → Tape), efficient f g ∧
      ∀ {n : ℕ} [Nonempty (Fin n)] (X : Instance (Fin n)) {ε : ℚ}, 0 < ε → ε ≤ 1 →
      let d := ⌈1 / ε⌉₊
      ∃ (m : ℕ) (Z : Instance (Fin m)) (id : Fin m → QueueId), 0 < m ∧ m ≤ n^2 ∧
        f (input ε X) = queueCode (rows Z, List.ofFn id) ∧ sizeBounds (4*d) Z ∧
        (∀ i j, id i = id j → Z.height i = Z.height j ∧
          (Z.start i < Z.start j → Z.stop i ≤ Z.stop j)) ∧
        (Finset.univ.image id).card ≤ queueLimit d ∧
        ∀ (a : ℝ), 1 ≤ a → ∀ (y : Fin m → ℚ) (C : ℝ),
          Z.Approx a (fun i => (y i : ℝ)) C →
          ∃ (z : Fin n → ℚ) (B : ℝ), g (input ε X, output y) = output z ∧
            X.Approx (a * (1 + ε)) (fun i => (z i : ℝ)) B := by
  obtain ⟨f, g, hf, hg, spec⟩ := DSA.queue_reduction_on_tapes
  refine ⟨f, g, ⟨hf, hg⟩, ?_⟩
  intro n hn X ε hε h1
  obtain ⟨m, Z, id, hm, hmn, he, ⟨hi, hp, hl, hk, hq, hc⟩, hr⟩ := spec X hε h1
  exact ⟨m, Z, id, hm, hmn, he, ⟨hi, hp, hl, hk⟩, hq, hc, hr⟩

/-- Theorem 5. A polynomial-time packing with additive excess E above the
peak L. Here h is the largest height and k is the bit length of floor(L/h).
Taking eleventh powers keeps the inequality rational. -/
theorem smallRequests :
    ∃ (pack : List Row → List ℚ) (c b : ℕ),
      ComputableInTimeAndSpaceOfLength pack (encList rowCode) outputCode
        (fun N => c * (N+1)^b) (fun N => c * (N+1)^b) ∧ pack [] = [] ∧
      ∀ {n : ℕ} [Nonempty (Fin n)] (X : Instance (Fin n)),
        let L := X.peak
        let h := ((rows X).map (fun r => r.2.2)).foldr max 0
        let k := (⌊L / h⌋₊).log2 + 1
        ∃ (y : Fin n → ℚ) (E : ℚ), pack (rows X) = List.ofFn y ∧
          X.Fits (fun i => (y i : ℝ)) (↑(L+E) : ℝ) ∧ 0 ≤ E ∧
          E^11 ≤ (10^27)^11 * h^3 * (k : ℚ)^12 * L^8 := by
  obtain ⟨htime, hpack⟩ := Machine.Boxing.Fine.sharper_boxing
  obtain ⟨t, s, ht, hs, hm⟩ := htime.exists_bounds
  obtain ⟨c, b, hb⟩ := Cslib.polynomiallyBounded_iff_le.mp (ht.add hs)
  refine ⟨Machine.Boxing.Fine.pack, c, b, hm.mono ?_ ?_, Machine.Boxing.Fine.pack_nil, ?_⟩
  · intro xs
    exact (Nat.le_add_right _ _).trans (hb _)
  · intro xs
    exact (Nat.le_add_left _ _).trans (hb _)
  · intro n hn X
    obtain ⟨y, E, he, hf, hp, hl⟩ := hpack X
    refine ⟨y, E, he, hf, hp, ?_⟩
    simp only [Nat.cast_add, Nat.cast_one]
    exact hl

end DSA.Palomar

/-! ## Quantitative results for the combined draft

The first two implications isolate the recovery and decision calculations.
The final statement concerns the explicit reduction from formulas. -/

namespace DSA.Palomar
open DSA.Hardness

/-- Quantitative recovery, conditional on the prefix and test observations
for small excess. Every real packing yields a matching. A lower bound on
the deficit of every matching implies the logarithmic height gap. -/
theorem matchingRecovery {ι : Type} [Fintype ι] {X : Instance ι} {h : ι → ℕ}
    {m q K L z ℓ : ℕ} {v : Fin 3 → Fin m → Fin q}
    (hi : X.Integral h) (hk : X.peak = K) (hm : 2 ≤ m) (hq : q ≤ m)
    (ht : 2*m-1 = 3^ℓ) (hL : L = Nat.clog 2 m) (hz : z = max 1 (Nat.clog 3 L))
    (hK : K = (2*m-1) * (840*L))
    (obs : ∀ D : ℕ, 7 * 3^z * D < K → ∀ y : ι → ℕ,
      X.Fits (fun j => (y j : ℝ)) ((K+D : ℕ) : ℝ) → Observations v L z ℓ K D)
    {H : ℝ} (hf : X.Feasible H) :
    ∃ M : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑M) ∧
      q ≤ M.card + 9 * (⌊H⌋₊ - K) ∧
      ∀ γ : ℝ, 0 ≤ γ → γ * m ≤ ((q - M.card : ℕ) : ℝ) →
        (1 + (γ / 15120) / (Real.log K / Real.log 2)) * K ≤ H := by
  exact DSA.Hardness.matchingRecovery hi hk hm hq ht hL hz hK obs hf

/-- At the chosen accuracy, comparing the returned height with the threshold
decides the input. The comparison uses only the peak and the denominator. -/
theorem gapDecision {S K A C : ℕ} {c : ℝ} {ι : Type} [Fintype ι]
    {X : Instance ι} {yes : Prop} (hS : 2 ≤ S) (hK : 2 ≤ K) (hsize : K ≤ S ^ A)
    (hC : A < C) (hgap : (A : ℝ) < C * c) (hpeak : X.peak = K)
    (hyes : yes → X.Feasible K)
    (hno : ¬yes → ∀ T, X.Feasible T → (1 + c / (Real.log K / Real.log 2)) * K ≤ T) :
    let d := C * Nat.clog 2 S
    0 < d ∧ K ≤ 2 ^ d ∧ S ≤ 2 ^ (d / C) ∧ 2 ^ (d / C) < 2 * S ∧
    1 / (d : ℝ) < c / (Real.log K / Real.log 2) ∧
    ∀ y H, X.Approx (1 + 1 / (d : ℝ)) y H →
      (H ≤ (1 + 1 / (d : ℝ)) * X.peak ↔ yes) := by
  exact DSA.Hardness.transfer hS hK hsize hC hgap hpeak hyes hno

/-- For every list length there is an explicit double cover with a linear
matching deficit. The assertion includes the isolated padding triples. -/
theorem doubleCover (m : ℕ) :
    ∃ (q : ℕ) (v : Fin 3 → Fin m → Fin q) (w : Fin m → ℕ),
      q ≤ m ∧ (∀ i, 1 ≤ w i ∧ w i ≤ 2) ∧
      (∀ g x, (∑ i, if v g i = x then w i else 0) = 2) ∧
      ∀ M : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑M) → M.card + m / 4 ≤ q := by
  exact DSA.Hardness.Parity.obstruction m

/-- Basic gap reduction for formulas with three literal positions per clause.
The same timed instance works for all budgets and gap parameters. Its
constant-load variant has exactly the same feasible real heights. -/
theorem formulaGap {M V : ℕ} (hM : 0 < M) (f : Fin M × Fin 3 → Fin V)
    (want : Fin M × Fin 3 → Bool) :
    let ℓ := Nat.clog 3 (2*(21*M)-1)
    let m := 21*M + ((3^ℓ+1)/2-21*M)
    let L := Nat.clog 2 m
    let z := max 1 (Nat.clog 3 L)
    let K := (2*m-1)*(840*L)
    let n := (56*L+25)*m+3^z-7
    let T := 56*L*m+17+5*((3^z-1)/2)+8*(ℓ-z)
    let bad := fun a : Fin V → Bool =>
      (Finset.univ.filter fun c : Fin M => ∀ j : Fin 3, a (f (c,j)) ≠ want (c,j)).card
    21*M ≤ m ∧ m ≤ 63*M ∧ 2*m-1 = 3^ℓ ∧ 2 ≤ K ∧
    ∃ (ι : Type) (_ : Fintype ι) (I : Instance ι),
      Fintype.card ι = n ∧ I.peak = K ∧
      (∀ i, ∃ s e h : ℕ, I.start i = s ∧ I.stop i = e ∧ e ≤ T ∧ I.height i = h) ∧
      (I.Feasible K ↔ ∃ a : Fin V → Bool, ∀ c : Fin M, ∃ j : Fin 3, a (f (c,j)) = want (c,j)) ∧
      (∀ b : ℕ, (∀ v, (Finset.univ.filter fun i => f i = v).card ≤ b) →
        let r := max 1 (b/2)
        (∀ H, I.Feasible H → ∃ a, bad a ≤ r * (9*(⌊H⌋₊ - K))) ∧
        ∀ β : ℝ, 0 < β → (∀ a, β*M ≤ bad a) → ∀ H, I.Feasible H →
          (1 + (β / (((63 : ℕ) : ℝ) * (r : ℝ)) / 15120) / (Real.log K / Real.log 2)) * K ≤ H) ∧
      ∃ (κ : Type) (_ : Fintype κ) (Z : Instance κ),
        n ≤ Fintype.card κ ∧ Fintype.card κ ≤ n + m*(56*L*m+16) ∧
        (∀ i, ∃ s e h : ℕ, Z.start i = s ∧ Z.stop i = e ∧ e ≤ T ∧ Z.height i = h) ∧
        Z.peak = K ∧ (∀ t : ℚ, 0 ≤ t → t < T → Z.load t = K) ∧
        ∀ H, Z.Feasible H ↔ I.Feasible H := by
  intro ℓ m L z K n T bad
  let F : Triples.Formula M V := ⟨f,want⟩
  let P := Triples.Basic.output F hM
  let Z := Triples.Basic.filled F hM
  have p := Triples.Basic.scale hM
  obtain ⟨lo,hi⟩ := Triples.Basic.row_bounds hM
  obtain ⟨jobs,slots⟩ := Triples.Basic.counts F hM
  obtain ⟨pk,full,equiv,extra⟩ := Triples.Basic.constant_load F hM
  have endpoints {J : Type} (S : Prefix J) (e : S.T+1 = T) (i : J) :
      ∃ s d h : ℕ, S.input.start i = s ∧ S.input.stop i = d ∧ d ≤ T ∧ S.input.height i = h :=
    ⟨S.start i,S.stop i,S.height i,rfl,rfl,(S.endBy i).trans_eq e,rfl⟩
  refine ⟨lo,hi,p.ternary,Triples.Basic.peak_lower hM,_,_,P.input,jobs,
    Triples.Basic.exact_peak F hM,endpoints P slots,Triples.Basic.feasible_iff hM,?_,
    _,_,Z.input,?_,?_,endpoints Z slots,pk,?_,equiv⟩
  · intro b hb r
    exact ⟨fun _ hf => Triples.Basic.sound (F := F) hM hb hf,
      fun _ hβ hn => Triples.Basic.gap (F := F) hM hb hβ hn⟩
  · rw [Fintype.card_sum]
    exact jobs.symm.le.trans (Nat.le_add_right _ _)
  · rw [Fintype.card_sum]
    exact Nat.add_le_add jobs.le extra
  · intro t ht he
    apply full t ht
    rw [slots]
    exact he

end DSA.Palomar

namespace DSA.Palomar
open Cslib.Encoding Turing.MultiTapeTM

/-- Each pair gives a variable number and its satisfying value.
The outer list is a conjunction and each inner list a disjunction. -/
abbrev Clauses := List (List (ℕ × Bool))

def holds (φ : Clauses) : Prop :=
  ∃ a : ℕ → Bool, (φ.all fun C => C.any fun z => a z.1 == z.2) = true

/-- Endpoints and heights are binary, with the original list order. -/
abbrev Jobs := List (ℕ × ℕ × ℕ)

def wellFormed (s : Jobs) : Prop :=
  ∀ i : Fin s.length, (s.get i).1 < (s.get i).2.1 ∧ 0 < (s.get i).2.2

def decodeJobs (s : Jobs) (h : wellFormed s) : Instance (Fin s.length) where
  start i := (s.get i).1
  stop i := (s.get i).2.1
  height i := (s.get i).2.2
  valid i := by exact_mod_cast (h i).1
  pos i := by exact_mod_cast (h i).2

/-- One deterministic polynomial-time machine takes an arbitrary CNF
to a list of integer requests. No gap or incidence promise is required
on the input. All height comparisons allow arbitrary real placements. -/
theorem satGap :
    ∃ (c : ℝ) (r : Clauses → Jobs) (t s : ℕ → ℕ), 0 < c ∧
      (∃ a b : ℕ, ∀ n, t n ≤ a * (n+1)^b) ∧ (∃ a b : ℕ, ∀ n, s n ≤ a * (n+1)^b) ∧
      ComputableInTimeAndSpaceOfLength r (encList (encList (encProd encNat encBool)))
        (encList (encProd encNat (encProd encNat encNat))) t s ∧
      ∀ φ : Clauses, ∃ (K : ℕ) (h : wellFormed (r φ)),
        let I := decodeJobs (r φ) h
        let H := ((r φ).map (fun j => j.2.2)).toFinset
        2 ≤ K ∧ I.peak = K ∧ 10*(r φ).length ≤ K ∧ K ≤ 30*(r φ).length ∧
        (∀ i, ((r φ).get i).2.1 ≤ (r φ).length) ∧ H.card ≤ 5*Nat.clog 2 K+10 ∧
        (∀ j ∈ H, 16*Nat.clog 2 K ≤ j ∧ j*Nat.clog 2 K ≤ 39*K) ∧
        (holds φ → I.Feasible K) ∧
        (¬holds φ → ∀ B, I.Feasible B → (1+c/(Real.log K / Real.log 2))*K ≤ B) := by
  obtain ⟨c,r,hc,⟨t,s,ht,hs,time⟩,gap⟩ := DSA.Hardness.Wire.sat_gap
  refine ⟨c,r,t,s,hc,Cslib.polynomiallyBounded_iff_le.mp ht,
    Cslib.polynomiallyBounded_iff_le.mp hs,time,fun φ => ?_⟩
  obtain ⟨K,g,p⟩ := gap φ
  exact ⟨K,g.proper,g.low,g.peak,p.count.1,p.count.2,p.slots,p.distinct,p.small,g.yes,g.no⟩

end DSA.Palomar
