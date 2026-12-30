/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMTouch

@[expose] public section

/-!
# One inherited interval against the sorted requests
-/
namespace DSA.RAM.Marks
open Block
open Strips (width narrow two)
open Recover (Store Cmd Reg Base get got get_spec)
open scoped DSA.RAM.Block
variable {n a e j W u k : ℕ} {l r : ℕ → ℕ} {X : Instance ℕ}
    {xs ys zs : List ℕ} {I : Input} {s t : Store}
variable {f : Bits}

theorem vary_spec (h : Ready I l r n a u e (marked l r e j f) s) (hv : Loaded l r j s)
    (he : l e ≤ W ∧ r e ≤ W) (hj : l j ≤ W ∧ r j ≤ W) :
    ∃ t, Exec I vary s t (12*width W) ∧ Ready I l r n a u e (f.join (sample l r e j)) t ∧
      t.out = s.out := by
  have ht : earlier.eval s = decide (l j < l e) := by
    simp [earlier,Test.eval,compareInt,h.left,hv.left]
  have hl : longer.eval s = decide (r e < r j) := by
    simp [longer,Test.eval,compareInt,hv.right,h.right]
  have hw := two W
  have hc : earlier.cost s ≤ 3*width W := by
    simp only [Test.cost,earlier,h.left,hv.left]
    have := narrow he.1
    have := narrow hj.1
    omega
  have hd : longer.cost s ≤ 3*width W := by
    simp only [Test.cost,longer,hv.right,h.right]
    have := narrow hj.2
    have := narrow he.2
    omega
  by_cases ha : (sample l r e j).varies = true
  · have hh : Exec I vary s (s.put 11 1) (12*width W) := by
      by_cases h₁ : l j < l e
      · refine (Exec.yes (ht.trans (decide_eq_true h₁)) (Exec.const I s 11 1)).weaken ?_
        rw [show bits 1 = 2 from rfl];omega
      · have h₂ : r e < r j := by simpa [sample,h₁] using ha
        refine (Exec.no (ht.trans (decide_eq_false h₁))
          (Exec.yes (hl.trans (decide_eq_true h₂)) (Exec.const I s 11 1))).weaken ?_
        rw [show bits 1 = 2 from rfl];omega
    refine ⟨_,hh,?_,rfl⟩
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
      simp [Frame.put,Function.update,h.zero,h.one,h.addr,h.span,h.size,h.saved,h.left,h.right,
        h.used,marked,Bits.join,ha]
  · have h₁ : ¬ l j < l e := fun hh => ha (by simp [sample,hh])
    have h₂ : ¬ r e < r j := fun hh => ha (by simp [sample,hh])
    have hf : f.join (sample l r e j) = marked l r e j f := by simp [Bits.join,marked,ha]
    exact ⟨s,(Exec.no (ht.trans (decide_eq_false h₁))
      (Exec.no (hl.trans (decide_eq_false h₂)) (Exec.skip _))).weaken (by omega),
      hf.symm ▸ h,rfl⟩

def each : Cmd := read ▷ mark ▷ vary
def more : Test 12 := ⟨.less,2,4⟩
def inner : Cmd := .loop more each

theorem inner_spec (hs : Ready I l r n a u e f s) (ha : I.size ≤ W) (hn : n ≤ I.size)
    (hd : a + 2*xs.length = n) (he : l e ≤ W ∧ r e ≤ W) (hx : short l r W xs)
    (ht : Strips.Stream I a (pairs l r xs)) :
    ∃ t, Exec I inner s t ((xs.length+1)*(48*width W)) ∧
      Ready I l r n n u e (f.join (status l r e xs)) t ∧ t.out = s.out := by
  induction xs generalizing s a f with
  | nil =>
    have hz : a = n := by simpa using hd
    subst a
    have h₀ : more.eval s = false := by simp [more,Test.eval,hs.addr,hs.size,compareInt]
    have hf : f.join (status l r e []) = f := by simp [Bits.join,status]
    refine ⟨s,(Exec.done h₀).weaken ?_,hf.symm ▸ hs,rfl⟩
    simp only [Test.cost,more,hs.addr,hs.size,List.length_nil,zero_add,one_mul]
    have := narrow (hn.trans ha)
    have := two W
    omega
  | cons j xs ih =>
    rw [List.length_cons] at hd
    have hj := hx j List.mem_cons_self
    obtain ⟨hg,hc⟩ := counter_test (by omega : a ≤ n) hs.addr hs.size
    obtain ⟨v,h₁,hv,hv',ho,ht'⟩ := read_spec hs ha hj ht
    obtain ⟨w,h₂,hw,hw',ho'⟩ := mark_spec hv hv' he hj
    obtain ⟨q,h₃,hq,ho''⟩ := vary_spec hw hw' he hj
    obtain ⟨t,h₄,hh,ho'''⟩ := ih hq (by omega)
      (fun i hi => hx i (List.mem_cons_of_mem _ hi)) ht'
    rw [join_assoc,← join_cons] at hh
    refine ⟨t,(Exec.more (hg.mpr (by omega)) (h₁.seq (h₂.seq h₃)) h₄).weaken ?_,hh,
      ho'''.trans (ho''.trans (ho'.trans ho))⟩
    rw [List.length_cons,Nat.succ_mul (xs.length+1)]
    have := narrow (hn.trans ha)
    have := two W
    omega

end DSA.RAM.Marks
