/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireCalendar

@[expose] public section

namespace DSA.Hardness.Wire

abbrev Key := ℕ × ℕ × ℕ

def allKeys (N m : ℕ) : List Key :=
  (List.range N).product ((List.range 4).product (List.range m))

def make (N m : ℕ) (w : ℕ → ℕ → List Pulse) : List Job :=
  ((allKeys N m).filter fun z => Pulse.fires (w z.2.1 z.2.2) z.1).map
    fun z => Pulse.emit (w z.2.1 z.2.2) z.1

def duration (N : ℕ) (w : ℕ → ℕ → List Pulse) := Pulse.time (w 0 0) N - 1

variable {m : ℕ} {C : Calendar m} {w : ℕ → ℕ → List Pulse}

theorem Faithful.make (F : Faithful C w) :
    Prints (job C.tape) (make (C.last+1) m w) := by
  have E := (Prints.range (C.last+1)).product ((Prints.range 4).product (Prints.range m))
  let p := fun z : Key => Pulse.fires (w z.2.1 z.2.2) z.1
  let q := fun z : Fin (C.last+1) × Fin 4 × Fin m => C.replace z.1.val z.2.1 = true
  let k := fun z : Key => Pulse.emit (w z.2.1 z.2.2) z.1
  have e : ∀ z : Fin (C.last+1) × Fin 4 × Fin m,
      p (z.1.val,z.2.1.val,z.2.2.val) = true ↔ q z := by
    intro z
    dsimp only [p,Pulse.fires,q]
    rw [F.data _ _ _ (Nat.le_of_lt_succ z.1.isLt)]
  exact ((E.select p q e).map k).congr F.emit

theorem Faithful.duration (F : Faithful C w) (hm : 0 < m) :
    duration (C.last+1) w = C.tape.T := by
  have t := F.time 0 ⟨0,hm⟩ (C.last+1) le_rfl
  exact congrArg (· - 1) t

end DSA.Hardness.Wire
