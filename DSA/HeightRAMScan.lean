/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.HeightRAMRead

@[expose] public section

/-!
# First pass, retaining the largest signed level

The first height is assigned unconditionally. In particular zero is
never used as a lower bound for a nonempty prefix.
-/
namespace DSA.RAM.Height
open Finset Block
open scoped DSA.RAM.Block
variable {n : ℕ} {X : Instance (Fin n)} {ε : ℚ}

variable {s : State} {I : Input} {i : ℕ}

def Max (X : Instance (Fin n)) (i : ℕ) (z : ℤ) :=
  (∀ j : Fin n, j.val < i → rank (X.height j) ≤ z) ∧
  ((i = 0 ∧ z = 0) ∨ ∃ j : Fin n, j.val < i ∧ z = rank (X.height j))

def take (i : ℕ) (z a : ℤ) := if i = 0 then a else max z a

theorem Max.next {z : ℤ} (h : Max X i z) (hi : i < n) :
    Max X (i+1) (take i z (rank (X.height ⟨i,hi⟩))) := by
  constructor
  · intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with he|hl
    · have he' : j = ⟨i,hi⟩ := Fin.ext he
      rw [he',take]
      split
      · exact le_rfl
      · exact le_max_right _ _
    · rw [take,ite_eq_right (by omega : i ≠ 0)]
      exact (h.1 _ hl).trans (le_max_left _ _)
  · right
    unfold take
    split
    · exact ⟨⟨i,hi⟩,Nat.lt_succ_self _,rfl⟩
    · rename_i hn
      rcases le_total z (rank (X.height ⟨i,hi⟩)) with hl|hl
      · exact ⟨⟨i,hi⟩,Nat.lt_succ_self _,max_eq_right hl⟩
      · obtain ⟨j,hj,hz⟩ := h.2.resolve_left (fun h => hn h.1)
        exact ⟨j,by omega,(max_eq_left hl).trans hz⟩

theorem Max.bound {z : ℤ} (h : Max X i z) (ε : ℚ) : bits z ≤ W X ε := by
  rcases h.2 with ⟨_,rfl⟩|⟨j,_,rfl⟩
  · exact (by decide : bits 0 ≤ 10).trans (capacity X ε)
  · exact rank_fits X ε j

def first : Test 11 := ⟨.equal,3,10⟩
def higher : Test 11 := ⟨.less,7,6⟩
def save : Code := .atom (.intMove 7 6)
def select : Code := .cond first save (.cond higher save .skip)

theorem select_spec (h : Ready X ε (i+1) s) (hi : i < n) (h₁ : bits (s.reg 7) ≤ W X ε)
    (h₂ : bits (s.reg 6) ≤ W X ε) :
    ∃ t, Exec I select s t (fee (W X ε)) ∧ Ready X ε (i+1) t ∧ t.out = s.out ∧
      t.reg 7 = take i (s.reg 7) (s.reg 6) := by
  have hh : first.eval s = true ↔ i = 0 := by
    simp only [first,Test.eval,compareInt,h.cursor,h.four,decide_eq_true_eq]
    omega
  have he : higher.eval s = true ↔ s.reg 7 < s.reg 6 := by exact decide_eq_true_iff
  have hc : first.cost s ≤ 9*W X ε+1 := by
    simp only [first,Test.cost,h.cursor,h.four,show bits 4 = 4 by rfl]
    have hu := capacity X ε
    have := fits' (X := X) (ε := ε) (i := 2*(i+1)+2) (by omega)
    omega
  have hc' : higher.cost s ≤ 2*W X ε+1 := by unfold higher Test.cost; dsimp;omega
  have hv := capacity X ε
  have hm := Exec.move I s 7 6
  by_cases hn : i = 0
  · refine ⟨_,(Exec.yes (hh.mpr hn) hm).weaken ?_,h.update _,rfl,?_⟩
    · apply le_trans _ (linear _);omega
    · simp [Frame.put,take,hn]
  have hno : first.eval s = false := Bool.eq_false_iff.mpr (mt hh.mp hn)
  by_cases hl : s.reg 7 < s.reg 6
  · refine ⟨_,(Exec.no hno (Exec.yes (he.mpr hl) hm)).weaken ?_,h.update _,rfl,?_⟩
    · apply le_trans _ (linear _);omega
    · simp [Frame.put,take,hn,max_eq_right hl.le]
  · have hl' : higher.eval s = false := Bool.eq_false_iff.mpr (mt he.mp hl)
    refine ⟨_,(Exec.no hno (Exec.no hl' (Exec.skip _))).weaken ?_,h,rfl,?_⟩
    · apply le_trans _ (linear _);omega
    · simp [take,hn,max_eq_left (le_of_not_gt hl)]

def scan : Code := fetch ▷ level ▷ select

structure Scanning (X : Instance (Fin n)) (ε : ℚ) (i : ℕ) (s : State) : Prop
    extends Ready X ε i s where
  best : Max X i (s.reg 7)
  out : s.out = []

theorem scan_spec (h : Scanning X ε i s) (hi : i < n) :
    ∃ t, Exec (input X ε) scan s t (fee (3*allowance X ε i)) ∧ Scanning X ε (i+1) t := by
  obtain ⟨u,hu,hr,h₇,ho,ha⟩ := fetch_spec h.toReady hi
  let j : Fin n := ⟨i,hi⟩
  have hp := (Round.repr_pos (X.pos j)).1
  obtain ⟨v,hv,hres⟩ := level_spec (I := input X ε) ha
    (by change 0 < (X.height j).num.natAbs;omega) (X.height j).den_pos
  have hv₇ : v.reg 7 = s.reg 7 := (hres.reg 7 (by decide) (by decide) (by decide)).trans h₇
  have hv₆ : v.reg 6 = rank (X.height j) := hres.value
  obtain ⟨t,ht,hr',ho',he⟩ := select_spec (I := input X ε) (hr.result hres) hi
    (by rw [hv₇];exact h.best.bound ε) (by rw [hv₆]; exact rank_fits _ _ _)
  refine ⟨t,(hu.seq (hv.seq ht)).weaken ?_,hr',?_,ho'.trans (hres.out.trans (ho.trans h.out))⟩
  · apply le_trans (Nat.add_le_add_left (fee_add _ _) _)
    apply le_trans (fee_add _ _)
    apply fee_mono
    have hh := (Round.repr_pos (X.pos j)).2
    have he : bits (X.height j).num.natAbs = bits (X.height j).num := by simp [← hh]
    rw [allowance,dite_eq_left hi,Round.length]
    unfold j at he
    have := capacity X ε
    omega
  · rw [he,hv₇,hv₆]
    exact h.best.next hi

end DSA.RAM.Height
