/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireRestricted
public import DSA.Hardness.Rounds

@[expose] public section

/-!
# Binary queries for the two path problems

The second number is the proposed number of copies. Every job is
identified by its position, including when its three fields coincide
with those of another job. The Boolean flag selects two demands and
capacity fourteen, or three demands and capacity twenty-four.
-/

namespace DSA.Hardness.Wire.Round
open Finset Turing.MultiTapeTM ComputableInPolyTime

def capacity (two : Bool) : ℕ := if two then 14 else 24

def allowed (two : Bool) : Finset ℕ := if two then {3,4} else {5,6,7}

def path (s : List Job) (h : Proper s) : Prefix (Fin s.length) where
  T := univ.sup (fun i => (s.get i).2.1)
  start i := (s.get i).1
  stop i := (s.get i).2.1
  height i := (s.get i).2.2
  red _ := true
  valid i := (h i).1
  pos i := (h i).2
  endBy i := Nat.le_succ_of_le (le_sup (f := fun i => (s.get i).2.1) (mem_univ i))

structure Valid (two : Bool) (x : Query) : Prop where
  proper : Proper x.2.2
  positive : 0 < x.1
  low : 2 ≤ x.2.1
  bounded : x.2.1 ≤ 2^x.1
  peak : (read x.2.2 proper).peak = ((x.2.1 * capacity two : ℕ) : ℚ)
  demands : palette x.2.2 ⊆ allowed two

def Separates (two : Bool) (A : Set Query) : Prop :=
  ∀ x : Query, ∀ h : Valid two x,
    ((path x.2.2 h.proper).RoundSAP x.2.1 (capacity two) → x ∈ A) ∧
    (x ∈ A → ∃ N, (path x.2.2 h.proper).RoundUFP N (capacity two) ∧
      (N : ℝ) ≤ (1+1/(x.1 : ℝ))*x.2.1)

variable {I : Type} {P : Prefix I} {s : List Job} {N w d m : ℕ} {two : Bool}

theorem sap (h : Prints (job P) s) (hs : Proper s) (ok : P.RoundSAP N w) :
    (path s hs).RoundSAP N w := by
  obtain ⟨e,he⟩ := h.index
  obtain ⟨a⟩ := ok
  refine ⟨⟨a.room ∘ e,a.offset ∘ e,?_,?_⟩⟩
  · intro i
    simpa only [path,he,job,Function.comp_apply] using a.inside (e i)
  · intro i j ne meet same
    have meet' : P.input.Meet (e i) (e j) := by
      simpa only [Prefix.input,Instance.Meet,path,he,job] using meet
    simpa only [path,he,job,Function.comp_apply] using a.apart _ _ (e.injective.ne ne) meet' same

variable [Fintype I]

theorem ufp (h : Prints (job P) s) (hs : Proper s) (ok : (path s hs).RoundUFP N w) :
    P.RoundUFP N w := by
  obtain ⟨e,he⟩ := h.index
  obtain ⟨f,hf⟩ := ok
  refine ⟨f ∘ e.symm,fun r t => ?_⟩
  refine le_trans (le_of_eq ?_) (hf r t)
  symm
  apply Finset.sum_equiv e
  · intro i
    simp only [Prefix.mem_present,Prefix.Active,path,he,job,Prefix.bucket,mem_filter,
      Function.comp_apply,Equiv.symm_apply_apply,mem_univ,true_and]
  · intro i _
    simp only [path,he,job]

theorem valid (h : Prints (job P) s) (hd : 0 < d)
    (low : 2 ≤ m) (bound : m ≤ 2^d) (pk : P.input.peak = ((m * capacity two : ℕ) : ℚ))
    (demands : ∀ i, P.height i ∈ allowed two) : Valid two (d,m,s) := by
  refine ⟨h.proper,hd,low,bound,(h.peak h.proper).trans pk,?_⟩
  change palette s ⊆ allowed two
  rw [h.palette]
  intro a ha
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  exact demands i

theorem separates {Y : Prop} {A : Set Query} {g : ℝ}
    (h : Prints (job P) s) (hx : Valid two (d,m,s)) (sep : Separates two A)
    (yes : Y → P.RoundSAP m (capacity two))
    (no : ¬Y → ∀ N, P.RoundUFP N (capacity two) → g ≤ (N : ℝ))
    (lt : (1+1/(d : ℝ))*m < g) : Y ↔ (d,m,s) ∈ A := by
  constructor
  · intro y
    exact (sep _ hx).1 (sap h hx.proper (yes y))
  · intro acc
    by_contra neg
    obtain ⟨N,hN,bound⟩ := (sep _ hx).2 acc
    exact (not_lt_of_ge (no neg N (ufp h hx.proper hN))) (bound.trans_lt lt)

/-- A feasible number of copies for Round-UFP with the absolute
approximation guarantee measured against Round-SAP suffices. -/
def Good (two : Bool) (v : Query → ℕ) : Prop :=
  ∀ x : Query, ∀ h : Valid two x,
    (path x.2.2 h.proper).RoundUFP (v x) (capacity two) ∧
    ∀ n, (path x.2.2 h.proper).RoundSAP n (capacity two) →
      (v x : ℝ) ≤ (1+1/(x.1 : ℝ))*n

def countTest (x : Query) (N : ℕ) := checkValue x.1 x.2.1 (N,1)

theorem poly_countTest :
    ComputableInPolyTime (fun z : Query × ℕ => countTest z.1 z.2)
      (encProd encQuery encNat) encBool := by
  have x := fst encQuery encNat
  exact poly_checkValue x.fst' x.snd'.fst' ((snd encQuery encNat).prod (const 1))

theorem countTest_iff {x : Query} (hd : 0 < x.1) (N : ℕ) :
    countTest x N = true ↔ (N : ℝ) ≤ (1+1/(x.1 : ℝ))*x.2.1 := by
  simpa only [countTest,value,Nat.cast_one,div_one] using
    checkValue_iff hd x.2.1 (N,1) (by decide : 0 < 1)

theorem tests_count {v : Query → ℕ} (good : Good two v) :
    TestsFor (Separates two) encNat v := by
  refine ⟨_,poly_countTest,?_⟩
  intro x hx
  obtain ⟨feas,approx⟩ := good x hx
  exact ⟨fun y => (countTest_iff hx.positive _).mpr (approx _ y),
    fun y => ⟨_,feas,(countTest_iff hx.positive _).mp y⟩⟩

end DSA.Hardness.Wire.Round
