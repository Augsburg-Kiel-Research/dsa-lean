/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupTariff

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block


namespace Frames

variable {m n v : Mem} {I : Words} {B i j k l a d r x y h R N : ℕ}
    {u t : Fin 8} {o : Fin 3} {b : Bool}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Config ι B} {c : Call ι} {A : Finset ι}
open DSA.Machine.Boxing.Outer (Answer combine)
variable {Y Z : Answer}

variable {P Q : ℕ → Prop}

variable {u : Call ι} {S : Finset ι}

def visit := pop ▷ branch .less (.lit 0) (reg 43) expand .skip
def walk := loop (reg 58) (reg 57) visit
def group := push 0 ▷ walk

/-- A prefix of the stack loop, with arbitrary pending subtrees as
continuation. Thus the time for a subtree can be proved by induction
without unrolling or specializing the RAM program. -/
def Prefix (B : ℕ) (I : Words) (m n : Mem) (k : ℕ) :=
  ∀ v l, Runs B I walk n v l → Runs B I walk m v (k+l)

theorem Prefix.trans (h : Prefix B I m n k) (p : Prefix B I n v l) :
    Prefix B I m v (k+l) := by
  intro t r hr
  rw [add_assoc]
  exact h _ _ (p _ _ hr)

theorem Prefix.cheaper (h : Prefix B I m n k) (e : k ≤ l) : Prefix B I m n l :=
  fun _ _ ht => (h _ _ ht).weaken (by omega)

omit [DecidableEq ι] in
theorem Env.more (h : Env C Y (x+basePtr C.N C.R) m) (hx : afterTmp C.N C.R ≤ x)
    (hu : Runs B I visit m n k) : Prefix B I m n (k+1) := by
  have he : (reg 58).val I m < (reg 57).val I m := by
    change m 58 < m 57
    rw [h.base,h.cursor]
    have hp : 0 < basePtr C.N C.R := by unfold basePtr loc;omega
    omega
  intro v l hh
  exact Runs.cont trivial trivial he (by decide) (by decide) hu hh

omit [DecidableEq ι] in
theorem Env.finish (I : Words) (h : Env C Y (afterTmp C.N C.R) m) :
    Runs B I walk m m 1 := by
  apply Runs.finish (a := reg 58) (b := reg 57) visit trivial trivial _ (by decide) (by decide)
  change m 57 ≤ m 58
  rw [h.cursor,h.base]

omit [DecidableEq ι] in
omit [Fintype ι] in
theorem todo_test (B : ℕ) (I : Words) (p : m 43 = c.todo.length) :
    Checks B I m (branch .less (.lit 0) (reg 43)) (c.todo ≠ []) 1 :=
  ((lit 0).lt (register p)).congr List.length_pos_iff

theorem leaf (h : Env C Y (x+basePtr C.N C.R) m) (hv : Exact.Valid B I)
    (hf : Fits Y c.todo.length C.N) (hx : afterTmp C.N C.R ≤ x)
    (hg : Legal C r A c) (p : Saved C c x m) (he : c.todo = []) :
    ∃ n, Prefix B I m n (allowance C r c) ∧ Fixed C.N C.R x m n ∧
      Env C Y x n ∧ rowStable C c m n := by
  obtain ⟨n,hn,ha,hh,hl,hr⟩ := h.load hv hf hx hg p
  have ht := (todo_test B I hl.todo.len).miss (c := expand)
    (not_not.mpr he) (Runs.skip B I n)
  have hu := hn.seq ht
  exact ⟨n,(h.more hx hu).cheaper (pop_le ..),ha,hh,fun i _ => hr i⟩

theorem branch_visit (h : Env C Y (x+basePtr C.N C.R) m) (hv : Exact.Valid B I)
    (hf : Fits Y c.todo.length C.N) (hx : afterTmp C.N C.R ≤ x)
    (hb : x+basePtr C.N C.R+basePtr C.N C.R ≤ B)
    (hg : Legal C (r+1) A c) (p : Saved C c x m) (he : c.todo ≠ []) :
    ∃ n, Prefix B I m n (fee C.R c+(1+expense C c)+1) ∧ Fixed C.N C.R x m n ∧
      Env C (combine Y (C.children c).partialOut) (x+basePtr C.N C.R+basePtr C.N C.R) n ∧
      rowStable C c m n ∧ Saved C (C.children c).left (x+basePtr C.N C.R) n ∧
      Saved C (C.children c).right x n := by
  obtain ⟨v,hu,ha,hh,hl,hr⟩ := h.load hv hf hx hg p
  obtain ⟨n,hn,hd,hh',hw,pl,pr⟩ := hh.expand hv hf hx hb hg hl
  have ht := (todo_test B I hl.todo.len).use (d := .skip) he hn
  have hs := hu.seq ht
  exact ⟨n,h.more hx hs,ha.trans hd,hh',fun i hi => (hw i hi).trans (hr i),pl,pr⟩

end Frames
end DSA.RAM.Grouping
