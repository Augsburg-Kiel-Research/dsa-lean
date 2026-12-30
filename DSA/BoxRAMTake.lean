/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMRead

@[expose] public section

/-!
# A RAM loop refines one call of fetch

The proof charges even the final failed test and an extra branch
when the cursor reaches the end before the strip is full.
-/
namespace DSA.RAM.Strips
open Block Box.Fast
open scoped DSA.RAM.Block
variable {k n d i j a b W : ℕ} {xs ys zs : List ℕ} {p q : ℕ → Bool}
variable {I : Input} {s t : Store}

def positive : Test 12 := ⟨.less,0,9⟩
def available : Test 12 := ⟨.less,5,3⟩
def live : Test 12 := ⟨.equal,11,0⟩

def takeStep : Cmd :=
  .cond available (read ▷ .cond live record .skip) (.atom (.intConst 9 0))
def take : Cmd := .loop positive takeStep

theorem Core.open_test (h : Core I W k n d p xs ys s) (ha : s.reg 9 = a) (hw : a ≤ W) :
    (positive.eval s = true ↔ 0 < a) ∧ positive.cost s ≤ 3*width W := by
  constructor
  · simp [positive,Test.eval,h.zero,ha,compareInt]
  · simp only [Test.cost,positive,h.zero,ha,show bits 0 = 1 from rfl]
    have := narrow hw
    have := two W
    omega

theorem Core.available_cost (h : Core I W k n d p xs ys s) : available.cost s ≤ 3*width W := by
  obtain ⟨ha,hb⟩ := h.first.cost
  have := two W
  simp only [Test.cost,available]
  omega

theorem Core.nonempty (h : Core I W k n d p (i::xs) ys s) : available.eval s = true := by
  obtain ⟨a,hs,he,_⟩ := h.first.loc
  simp [Test.eval,available,compareInt,hs,he]

theorem Core.live_cost (h : Core I W k n d p xs ys s) (hf : s.reg 11 = flag p i) :
    live.cost s ≤ 3*width W := by
  simp only [Test.cost,live,h.zero,hf,show bits 0 = 1 from rfl]
  have := flag_cost p i
  have := two W
  omega

theorem take_spec (h : Core I W k n d p xs ys s) (ha : s.reg 9 = a) (hw : a ≤ W) :
    let v := fetch p a xs
    ∃ t, Exec I take s t (tick W * (v.checks+1)) ∧
      Core I W k n d (disable v.chosen p) v.tail ys t ∧
      t.out = (words (label d v.chosen)).reverse ++ s.out := by
  induction xs generalizing s a p with
  | nil =>
    obtain ⟨he,hc⟩ := h.open_test ha hw
    cases a with
    | zero =>
      have hz : positive.eval s = false := by simpa using he
      refine ⟨s,(Exec.done hz).weaken ?_,h,rfl⟩
      simp only [fetch,tick];omega
    | succ a =>
      have hx : available.eval s = false := by
        simp [Test.eval,available,compareInt,h.first.empty]
      have ht : positive.eval (s.put 9 0) = false := by
        simp [Test.eval,positive,compareInt,Frame.put,Function.update,h.zero]
      have hc' : positive.cost (s.put 9 0) = 3 := by
        simp [Test.cost,positive,Frame.put,Function.update,h.zero]
        rfl
      refine ⟨_,(Exec.more (he.mpr (Nat.succ_pos a)) (Exec.no hx (Exec.const I s 9 0))
        (Exec.done ht)).weaken ?_,h.put 9 0 (by decide),rfl⟩
      have := h.available_cost
      have := two W
      simp only [fetch,tick,mul_one,show bits 0 = 1 from rfl]
      omega
  | cons i xs ih =>
    obtain ⟨he,hc⟩ := h.open_test ha hw
    cases a with
    | zero =>
      have hz : positive.eval s = false := by simpa using he
      refine ⟨s,(Exec.done hz).weaken ?_,h,rfl⟩
      simp only [fetch,tick];omega
    | succ a =>
      obtain ⟨u,hr,hu,h₉,h₁₀,h₁₁,ho⟩ := read_spec h
      have hg := he.mpr (Nat.succ_pos a)
      have hh := h.available_cost
      have hc' := hu.live_cost h₁₁
      have hm : live.eval u = p i := by
        simp [live,Test.eval,compareInt,h₁₁,hu.zero,flag]
      have ht := two W
      by_cases hj : p i = true
      · obtain ⟨w,hw',hwc,hwa,hwo⟩ :=
          record_spec hu (h₉.trans ha) hw h₁₀ (h.first.bound i List.mem_cons_self)
        obtain ⟨t,he',hc'',ho'⟩ := ih hwc hwa (by omega)
        rw [fetch,ite_eq_left hj]
        dsimp only
        have hf := fetch_skip h.first.nodup.notMem p a
        rw [hf] at he' hc'' ho'
        refine ⟨t,(Exec.more hg (Exec.yes h.nonempty (hr.seq (Exec.yes (hm.trans hj) hw')))
          he').weaken ?_,hc'',?_⟩
        · simp only [Nat.mul_succ]
          unfold tick
          omega
        · rw [ho',hwo,ho,words_label]
          simp
      · obtain ⟨t,he',hc'',ho'⟩ := ih hu (h₉.trans ha) hw
        rw [fetch,ite_eq_right hj]
        have hj' := hm.trans (Bool.eq_false_iff.mpr hj)
        refine ⟨t,(Exec.more hg (Exec.yes h.nonempty (hr.seq (Exec.no hj' (Exec.skip _))))
          he').weaken ?_,hc'',?_⟩
        · dsimp only
          simp only [Nat.mul_succ]
          unfold tick
          omega
        · rw [ho',ho]

end DSA.RAM.Strips
