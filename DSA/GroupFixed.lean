/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupPop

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

def required (j : ℕ) := constants j ∨ j = 58 ∨ (60 ≤ j ∧ j ≤ 65)
def protectedCol (j : ℕ) := (2 ≤ j ∧ j ≤ 4) ∨ j = 31

/-- State that survives an entire subtree, including every lower
stack frame. Locations in the dead part of the stack are unrestricted. -/
structure Fixed (N R x : ℕ) (m n : Mem) : Prop where
  reg : ∀ j, required j → n j = m j
  col : ∀ d, protectedCol d → ∀ i, i < N → n (loc d i) = m (loc d i)
  past : ∀ j, afterTmp N R ≤ j → j < x → n j = m j

theorem Fixed.trans (h : Fixed N R x m n) (p : Fixed N R y n v) (e : x ≤ y := by exact le_rfl) :
    Fixed N R x m v :=
  ⟨fun i hi => (p.reg i hi).trans (h.reg i hi),
    fun d hd i hi => (p.col d hd i hi).trans (h.col d hd i hi),
    fun i hi hu => (p.past i hi (hu.trans_le e)).trans (h.past i hi hu)⟩

theorem Fixed.fewer (h : Fixed N R y m n) (e : x ≤ y) : Fixed N R x m n :=
  ⟨h.reg,h.col,fun i hi hu => h.past i hi (hu.trans_le e)⟩

theorem Fixed.zone (x : ℕ) (h : Preserves N R P Q m n)
    (hp : ∀ j, required j → ¬P j) (hq : ∀ j, protectedCol j → ¬Q j) :
    Fixed N R x m n :=
  ⟨fun i hi => h.reg _ (by unfold required constants at hi;omega) (hp i hi),
    fun d hd i hi => h.col _ (by unfold protectedCol at hd;omega) (hq d hd) (small_slot hi _),
    fun _ hi _ => h.after hi⟩

theorem Below.fixed (h : Below x m n) (hx : afterTmp N R ≤ x) : Fixed N R x m n := by
  constructor
  · intro j hj
    unfold required constants at hj
    exact h.reg hx j (by omega) (by omega) (by omega)
  · intro d hd i hi
    exact h.col hx d (by unfold protectedCol at hd;omega) (small_slot hi _)
  · intro j hj hi
    unfold afterTmp basePtr loc at hj
    exact h _ hi (by omega) (by omega)

theorem Fixed.base (h : Fixed N R x m n) : n 58 = m 58 :=
  h.reg 58 (.inr (.inl rfl))

omit [DecidableEq ι] in
theorem Fixed.inputs (h : Fixed C.N C.R x m n) (p : InputFields C m) : InputFields C n := by
  have ha (j : ℕ) (hj : constants j) := h.reg j (.inl hj)
  have hc (j : ℕ) (hj : 2 ≤ j ∧ j ≤ 4) (i : ι) := h.col j (.inl hj) _ (C.tags i)
  constructor
  · rw [ha 0 (by unfold constants;decide)];exact p.capacity
  · rw [ha 8 (by unfold constants;decide)];exact p.scale
  · rw [ha 9 (by unfold constants;decide)];exact p.horizon
  · rw [ha 10 (by unfold constants;decide)];exact p.count
  · rw [ha 11 (by unfold constants;decide)];exact p.cube
  · rw [ha 12 (by unfold constants;decide)];exact p.sixth
  · rw [ha 32 (by unfold constants;decide)];exact p.level
  · rw [ha 33 (by unfold constants;decide)];exact p.mark
  · rw [ha 52 (by unfold constants;decide)];exact p.rows
  · rw [ha 96 (by unfold constants;decide)];exact p.base
  · intro i
    rw [hc 3 (by decide) i];exact p.start i
  · intro i
    rw [hc 4 (by decide) i];exact p.stop i
  · intro i
    rw [hc 2 (by decide) i];exact p.height i
  · intro i
    rw [hc 4 (by decide) i];exact p.limit i

theorem Fixed.saved (h : Fixed C.N C.R x m n) (p : Payload C c a 0 m)
    (hg : Legal C r A c) (hx : afterTmp C.N C.R ≤ a) (ha : a+basePtr C.N C.R ≤ x) :
    Payload C c a 0 n :=
  p.between hg (fun _ hi hu => h.past _ (hx.trans hi) (hu.trans_le ha))

def rowStable (C : Config ι B) (c : Call ι) (m n : Mem) :=
  ∀ i ∉ c.todo, n (loc 1 (C.tag i)) = m (loc 1 (C.tag i))

theorem sibling {u : Call ι} (h : rowStable C c m n) (g : RowsAt C u m)
    (hc : Legal C r A c) (hu : Legal C r A u) : RowsAt C u n := by
  intro i hi
  exact (h i (fun he => Finset.disjoint_left.mp hc.ready.fresh
    (hu.moving hi) (List.mem_toFinset.mpr he))).trans (g i hi)

end Frames
end DSA.RAM.Grouping
