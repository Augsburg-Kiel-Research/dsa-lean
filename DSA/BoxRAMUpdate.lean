/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMLoad

@[expose] public section

/-!
# Updating the component number and the maximum departure
-/
namespace DSA.RAM.Recover
open Block
open scoped DSA.RAM.Block
variable {b n i j d k W : ℕ} {l r c : ℕ → ℕ} {X : Instance ℕ}
    {xs ys zs : List ℕ} {gs : List (List ℕ)}
variable {a h : ℕ} {z : Job} {js : List Job} {I : Input}
variable {s t : Store}
open Strips (width narrow two)

def fresh : Test 12 := ⟨.less,0,7⟩
def gap : Test 12 := ⟨.less,6,9⟩
def longer : Test 12 := ⟨.less,6,10⟩
def raise : Cmd := .atom (.intMove 6 10)
def beginGroup : Cmd := .atom (.intBinary .add 5 5 1) ▷ raise
def update : Cmd :=
  .cond fresh beginGroup (.cond gap beginGroup (.cond longer raise .skip))

theorem Ready.raise (hs : Ready I b a h d s) (hv : Loaded l r c z s) :
    Ready I b a (r z.2) d (s.put 6 (r z.2)) ∧ Loaded l r c z (s.put 6 (r z.2)) := by
  refine ⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩⟩ <;>
    simp [Frame.put,Function.update,hs.zero,hs.one,hs.addr,hs.span,hs.size,hs.count,
      hv.new,hv.label,hv.start,hv.stop,hv.row]

theorem Ready.inc (hs : Ready I b a h d s) (hv : Loaded l r c z s) :
    Ready I b a h (d+1) (s.put 5 (d+1:ℕ)) ∧ Loaded l r c z (s.put 5 (d+1:ℕ)) := by
  refine ⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩⟩ <;>
    simp [Frame.put,Function.update,hs.zero,hs.one,hs.addr,hs.span,hs.size,hs.endAt,
      hv.new,hv.label,hv.start,hv.stop,hv.row]

theorem begin_spec (hs : Ready I b a h d s) (hv : Loaded l r c z s)
    (hz : Small l r c W z) (hd : d+1 ≤ W) :
    ∃ t, Exec I beginGroup s t (6*width W) ∧ Ready I b a (r z.2) (d+1) t ∧
      Loaded l r c z t ∧ t.out = s.out := by
  have he := Exec.binary I s .add 5 5 1 (by simp)
  rw [hs.count,hs.one,show evaluateInt .add d 1 = (d+1:ℕ) by simp [evaluateInt]] at he
  obtain ⟨hu,hh⟩ := hs.inc hv
  have hf := Exec.move I (s.put 5 (d+1:ℕ)) 6 10
  rw [hh.stop] at hf
  obtain ⟨ht,hl⟩ := hu.raise hh
  refine ⟨_,(he.seq hf).weaken ?_,ht,hl,rfl⟩
  have := Strips.inc_price hd
  have := narrow hz.stop
  have := two W
  omega

theorem update_spec (hs : Ready I b a h d s) (hv : Loaded l r c z s)
    (hz : Small l r c W z) (hd : d+1 ≤ W) (hh : h ≤ W) :
    ∃ t, Exec I update s t (20*width W) ∧ Ready I b a (far l r h z) (number l h d z) t ∧
      Loaded l r c z t ∧ t.out = s.out := by
  have h₀ : fresh.eval s = z.1 := by
    simp [fresh,Test.eval,compareInt,hs.zero,hv.new]
    cases z.1 <;> rfl
  have h₁ : gap.eval s = decide (h < l z.2) := by
    simp [gap,Test.eval,compareInt,hs.endAt,hv.start]
  have h₂ : longer.eval s = decide (h < r z.2) := by
    simp [longer,Test.eval,compareInt,hs.endAt,hv.stop]
  have hw := two W
  have hr := narrow hz.stop
  have hc : fresh.cost s ≤ 3*width W := by
    have hu : bits z.1.toNat ≤ 2 := by cases z.1 <;> decide
    simp only [Test.cost,fresh,hs.zero,hv.new,show bits 0 = 1 from rfl]
    omega
  have hg : gap.cost s ≤ 3*width W := by
    have := narrow hz.start
    have := narrow hh
    simp only [Test.cost,gap,hs.endAt,hv.start]
    omega
  have hl : longer.cost s ≤ 3*width W := by
    have := narrow hh
    simp only [Test.cost,longer,hs.endAt,hv.stop]
    omega
  by_cases hcut : cut l h z = true
  · rw [far,number,ite_eq_left hcut,ite_eq_left hcut]
    obtain ⟨t,he,ht,hu,ho⟩ := begin_spec hs hv hz hd
    refine ⟨t,?_,ht,hu,ho⟩
    by_cases hn : z.1 = true
    · exact (Exec.yes (h₀.trans hn) he).weaken (by omega)
    · have hp := (Bool.or_eq_true _ _).mp hcut |>.resolve_left hn
      exact (Exec.no (h₀.trans (Bool.eq_false_iff.mpr hn))
        (Exec.yes (h₁.trans hp) he)).weaken (by omega)
  · rw [far,number,ite_eq_right hcut,ite_eq_right hcut]
    have hn : fresh.eval s = false := h₀.trans (Bool.eq_false_iff.mpr
      fun ht => hcut (Bool.or_eq_true _ _ |>.mpr (.inl ht)))
    have hp : gap.eval s = false := h₁.trans (Bool.eq_false_iff.mpr
      fun ht => hcut (Bool.or_eq_true _ _ |>.mpr (.inr ht)))
    by_cases he : h < r z.2
    · rw [max_eq_right he.le]
      have ht := Exec.move I s 6 10
      rw [hv.stop] at ht
      obtain ⟨hu,hv'⟩ := hs.raise hv
      refine ⟨_,(Exec.no hn (Exec.no hp (Exec.yes (h₂.trans (decide_eq_true he)) ht))).weaken ?_,
        hu,hv',rfl⟩
      omega
    · rw [max_eq_left (le_of_not_gt he)]
      refine ⟨_,(Exec.no hn (Exec.no hp (Exec.no (h₂.trans (decide_eq_false he))
        (Exec.skip _)))).weaken ?_,hs,hv,rfl⟩
      omega

end DSA.RAM.Recover
