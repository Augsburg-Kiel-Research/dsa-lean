/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ExactRAMLoop

@[expose] public section

namespace DSA.RAM.Exact

open Block
open scoped DSA.RAM.Block

abbrev Guard := Cmd → Cmd → Cmd

def branch (op : Comparison) (a b : E) : Guard :=
  fun l r => pair a b ▷ .cond (test op) l r

def conjunction (f g : Guard) : Guard := fun c d => f (g c d) d
def disjunction (f g : Guard) : Guard := fun c d => f c (g c d)
def negate (f : Guard) : Guard := fun c d => f d c
def implication (f g : Guard) : Guard := disjunction (negate f) g

def Checks (B : ℕ) (I : Words) (m : Mem) (f : Guard) (P : Prop) (x : ℕ) :=
  ∀ c d n y, (P → Runs B I c m n y) → (¬P → Runs B I d m n y) →
    Runs B I (f c d) m n (x+y)

namespace Checks
variable {B x y : ℕ} {I : Words} {m : Mem} {f g : Guard} {P Q : Prop}
    {a b : E} {op : Comparison}

theorem atom (op : Comparison) (ha : a.safe B I m) (hb : b.safe B I m)
    (ht : compareInt op (a.val I m) (b.val I m) = true ↔ P)
    (fa : Fit a := by decide) (fb : Fit b := by decide) :
    Checks B I m (branch op a b) P 1 := by
  intro c d n y hc hd hi hm s hs
  obtain ⟨t,he,ho,hr⟩ := prepare hi hm hs ha hb fa fb
  have hh : (test op).eval t = true ↔ P := by
    rw [Test.eval,test,hr.left,hr.right]
    exact ht
  have := hr.cost op
  rw [add_mul,one_mul]
  by_cases hp : P
  · obtain ⟨u,hu,hv,hw⟩ := hc hp hi hm t hr.has
    exact ⟨_,(he.seq (.yes (hh.mpr hp) hu)).weaken (by omega),hv.trans ho,hw⟩
  · have hn : (test op).eval t = false := by simpa [hp] using hh
    obtain ⟨u,hu,hv,hw⟩ := hd hp hi hm t hr.has
    exact ⟨_,(he.seq (.no hn hu)).weaken (by omega),hv.trans ho,hw⟩

theorem and (h : Checks B I m f P x) (g' : Checks B I m g Q y) :
    Checks B I m (conjunction f g) (P ∧ Q) (x+y) := by
  intro c d n z hc hd
  rw [add_assoc]
  exact h _ _ _ _ (fun hp => g' _ _ _ _ (fun hq => hc ⟨hp,hq⟩)
    (fun hq => hd (fun v => hq v.2))) (fun hp => (hd (fun v => hp v.1)).weaken (by omega))

theorem or (h : Checks B I m f P x) (g' : Checks B I m g Q y) :
    Checks B I m (disjunction f g) (P ∨ Q) (x+y) := by
  intro c d n z hc hd
  rw [add_assoc]
  exact h _ _ _ _ (fun hp => (hc (.inl hp)).weaken (by omega))
    (fun hp => g' _ _ _ _ (fun hq => hc (.inr hq)) (fun hq => hd (fun v => v.elim hp hq)))

theorem not (h : Checks B I m f P x) : Checks B I m (negate f) (¬P) x :=
  fun _ _ _ _ hc hd => h _ _ _ _ (fun hp => hd (fun v => v hp)) hc

theorem congr (h : Checks B I m f P x) (he : P ↔ Q) : Checks B I m f Q x := (propext he) ▸ h

theorem imp (h : Checks B I m f P x) (g' : Checks B I m g Q y) :
    Checks B I m (implication f g) (P → Q) (x+y) :=
  (h.not.or g').congr (or_iff_not_imp_left.trans (by simp))

theorem use (h : Checks B I m f P x)
    {c d : Cmd} {n : Mem} (hp : P) (hc : Runs B I c m n y) :
    Runs B I (f c d) m n (x+y) :=
  h _ _ _ _ (fun _ => hc) (fun u => (u hp).elim)

theorem miss (h : Checks B I m f P x)
    {c d : Cmd} {n : Mem} (hp : ¬P) (hd : Runs B I d m n y) :
    Runs B I (f c d) m n (x+y) :=
  h _ _ _ _ (fun u => (hp u).elim) (fun _ => hd)

end Checks

end DSA.RAM.Exact
