/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.TwoSeatPath

@[expose] public section

/-!
## Repeating calendar ranks

When a rank occurs several times, each occurrence gets the same arrival,
departure and height. The label of the occurrence remains available for
placement. A bijection numbers the copies in the placement and the rooms
by ordinary calendar indices.
-/

namespace DSA.Hardness.Calendar

variable {m r : ℕ} (C : Calendar m) (rankOf : Fin r → Fin m)

/-- Pull back all rank data along a map that may repeat ranks. -/
def byRank : Calendar r where
  last := C.last
  span := C.span
  replace := C.replace
  delay n a x := C.delay n a (rankOf x)
  height n a x := C.height n a (rankOf x)
  duration := C.duration
  initial := C.initial
  instant := C.instant
  early n a x := C.early n a (rankOf x)
  pos n a x := C.pos n a (rankOf x)

def original (i : (C.byRank rankOf).Job) : C.Job :=
  ⟨(i.val.1,i.val.2.1,rankOf i.val.2.2), i.property⟩

theorem original_current (n : ℕ) (a : Fin 4) (x : Fin r) :
    C.original rankOf ((C.byRank rankOf).current n a x) = C.current n a (rankOf x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [current, current]
    by_cases h : n+1 ≤ C.last ∧ C.replace (n+1) a = true
    · have h' : n+1 ≤ (C.byRank rankOf).last ∧ (C.byRank rankOf).replace (n+1) a = true := h
      rw [dite_eq_left h, dite_eq_left h']
      rfl
    · have h' : ¬ (n+1 ≤ (C.byRank rankOf).last ∧ (C.byRank rankOf).replace (n+1) a = true) := h
      rw [dite_eq_right h, dite_eq_right h']
      exact ih

theorem byRank_height (i : (C.byRank rankOf).Job) :
    (C.byRank rankOf).tape.height i = C.tape.height (C.original rankOf i) := rfl

theorem byRank_start (i : (C.byRank rankOf).Job) :
    (C.byRank rankOf).tape.start i = C.tape.start (C.original rankOf i) := rfl

theorem byRank_stop (i : (C.byRank rankOf).Job) :
    (C.byRank rankOf).tape.stop i = C.tape.stop (C.original rankOf i) := by
  let D := C.byRank rankOf
  have ends : D.ends i = C.ends (C.original rankOf i) := by
    ext t
    rw [D.mem_ends, C.mem_ends]
    apply or_congr_right
    constructor
    · rintro ⟨j, ⟨a,x,step⟩,s⟩
      exact ⟨C.original rankOf j, ⟨a,congrArg rankOf x,step⟩,s⟩
    · rintro ⟨j, ⟨a,x,step⟩,s⟩
      let j' : D.Job := ⟨(j.val.1,j.val.2.1,D.rank i),j.property⟩
      refine ⟨j',⟨a,rfl,step⟩,?_⟩
      change C.birth (C.original rankOf j') = _
      have eq : C.original rankOf j' = j :=
        Subtype.ext (Prod.ext rfl (Prod.ext rfl x.symm))
      rwa [eq]
  change D.death i = C.death (C.original rankOf i)
  unfold death
  congr 1

end DSA.Hardness.Calendar

namespace DSA.Hardness.Two

variable {m k r : ℕ} (e : Fin r ≃ Index m k)

def number (ρ : Equiv.Perm (Index m k)) : Equiv.Perm (Fin r) :=
  e.trans (ρ.trans e.symm)

theorem number_eq {ρ σ : Equiv.Perm (Index m k)} {x y : Fin r}
    (h : number e ρ x = number e σ y) : ρ (e x) = σ (e y) :=
  e.symm.injective h

def oneCopy (m : ℕ) : Fin m ≃ Index m 1 :=
  ⟨fun i => (i,0), Prod.fst, fun _ => rfl, fun _ => Prod.ext rfl (Subsingleton.elim _ _)⟩

end DSA.Hardness.Two
