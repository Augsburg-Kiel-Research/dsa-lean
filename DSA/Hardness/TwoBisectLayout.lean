/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.TwoBisectData
public import DSA.Hardness.TwoSeatIndex

@[expose] public section

/-!
## Pairing rooms for a double cover

Each old request has two occurrences in the repeated calendar. Put the
rooms numbered (r,0) and (r,1) next to one another inside a single
room of twice the width. This makes all offsets integral before the
final rescaling.
-/

namespace DSA.Hardness
open Spacing

variable {m r w : ℕ}

namespace Prefix.Layout

variable {I : Type} {S : Prefix I} (L : S.Layout r w) (e : Fin r ≃ Fin m × Fin 2)

def side (i : I) := (e (L.room i)).2.val * w

theorem next_side {i j : I} (lt : (e (L.room i)).2 < (e (L.room j)).2) :
    L.side e i + L.offset i + S.height i ≤ L.side e j + L.offset j := by
  have bound : L.side e i + w ≤ L.side e j := by
    unfold side
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right w lt
  have := L.inside i
  omega

/-- Concatenating pairs of rooms preserves separation. -/
def pair : S.Layout m (2*w) where
  room i := (e (L.room i)).1
  offset i := L.side e i + L.offset i
  inside i := by
    have bound : L.side e i + w ≤ 2*w := by
      unfold side
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right w (e (L.room i)).2.isLt
    have := L.inside i
    omega
  apart := by
    intro i j ne meet same
    rcases lt_trichotomy (e (L.room i)).2 (e (L.room j)).2 with lt | eq | gt
    · exact .inl (L.next_side e lt)
    · have rooms : L.room i = L.room j := e.injective (Prod.ext same eq)
      have sep := L.apart i j ne meet rooms
      have sides : L.side e i = L.side e j := by unfold side; rw [rooms]
      unfold Separate at *
      omega
    · exact .inr (L.next_side e gt)

end Prefix.Layout

namespace Calendar

variable (C : Calendar m) (e : Fin r ≃ Two.Index m 2)

/-- The repeated request issued at the original step for the given
role, rank and copy. -/
def twinJob (u : C.Job × Fin 2) : (C.byRank (fun x => (e x).1)).Job :=
  ⟨(u.1.val.1,u.1.val.2.1,e.symm (C.rank u.1,u.2)), u.1.property⟩

theorem twin_original (u : C.Job × Fin 2) :
    C.original (fun x => (e x).1) (C.twinJob e u) = u.1 := by
  apply Subtype.ext
  exact Prod.ext rfl (Prod.ext rfl (congrArg Prod.fst (e.apply_symm_apply (C.rank u.1,u.2))))

theorem twin_injective : Function.Injective (C.twinJob e) := by
  intro u v he
  have jobs := congrArg (C.original (fun x => (e x).1)) he
  rw [C.twin_original, C.twin_original] at jobs
  have ranks : e.symm (C.rank u.1,u.2) = e.symm (C.rank v.1,v.2) :=
    congrArg (C.byRank (fun x => (e x).1)).rank he
  exact Prod.ext jobs (Prod.mk.inj (e.symm.injective ranks)).2

theorem twin_height (u : C.Job × Fin 2) :
    (C.byRank (fun x => (e x).1)).tape.height (C.twinJob e u) = C.tape.twins.height u := by
  rw [C.byRank_height, C.twin_original]
  rfl

theorem twin_meet {u v : C.Job × Fin 2} (meet : C.tape.twins.input.Meet u v) :
    (C.byRank (fun x => (e x).1)).tape.input.Meet (C.twinJob e u) (C.twinJob e v) := by
  simp only [Prefix.input, Instance.Meet, C.byRank_start, C.byRank_stop, C.twin_original]
  exact meet

def twinLayout (L : (C.byRank (fun x => (e x).1)).tape.Layout r w) :
    C.tape.twins.Layout m (2*w) where
  room u := (L.pair e).room (C.twinJob e u)
  offset u := (L.pair e).offset (C.twinJob e u)
  inside u := by
    rw [← C.twin_height e u]
    exact (L.pair e).inside _
  apart := by
    intro u v ne meet room
    rw [← C.twin_height e u, ← C.twin_height e v]
    exact (L.pair e).apart _ _ (fun h => ne (C.twin_injective e h)) (C.twin_meet e meet) room

end Calendar
end DSA.Hardness
