/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupPayload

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

def up := set (.lit 57) (reg 57 + reg 96)
def down := set (.lit 57) (reg 57 - reg 96)
def push (o : Fin 3) := carry true o ▷ up
def pop := down ▷ carry false 0

def fee (R : ℕ) (c : Call ι) := charge c.todo.length c.past.moving.length R + 1

def Below (x : ℕ) (m n : Mem) :=
  ∀ j, j < x → j ≠ 51 → j ≠ 57 → n j = m j

omit [Fintype ι] [DecidableEq ι] in
theorem Below.reg (h : Below x m n) (hx : afterTmp N R ≤ x)
    (j : ℕ) (hj : j < 128) (h1 : j ≠ 51) (h2 : j ≠ 57) :
    n j = m j := h _ (by unfold afterTmp basePtr loc at hx;omega) h1 h2

omit [Fintype ι] [DecidableEq ι] in
theorem Below.col (h : Below x m n) (hx : afterTmp N R ≤ x)
    (d : ℕ) (hd : d < 32) (hi : i < slots N R) : n (loc d i) = m (loc d i) :=
  h _ (by unfold afterTmp basePtr loc at *;omega) (by unfold loc;omega) (by unfold loc;omega)

theorem Payload.pushing (p : Payload C c 0 o m) (hg : Legal C r A c)
    (hm : Small B m) (hv : Exact.Valid B I) (hx : afterTmp C.N C.R ≤ x)
    (hp : m 57 = x) (hr : m 52 = C.R+1) (hs : m 96 = basePtr C.N C.R)
    (hb : x+basePtr C.N C.R ≤ B) :
    ∃ n, Runs B I (push o) m n (fee C.R c) ∧ Below x m n ∧
      n 57 = x+basePtr C.N C.R ∧ Payload C c x 0 n ∧ (∀ j, B ≤ j → n j = m j) := by
  obtain ⟨v,hu,ha,he⟩ := Payload.move (b := true) (x := x) p hg hm hv hx hp hr
  have hp' : v 57 = x := (ha _ (untouched hx (by decide) (by decide))).trans hp
  have hs' : v 96 = basePtr C.N C.R := (ha _ (untouched hx (by decide) (by decide))).trans hs
  have ht := ((register (B := B) (I := I) hp').add (register hs')).assign 57 hb
  have hw := hu.seq ht
  refine ⟨_,hw,?_,write_eq ..,?_,?_⟩
  · intro j hj h1 h2
    rw [write_ne h2]
    apply ha
    intro h
    obtain ⟨t,i,_,e⟩ := h.resolve_left h1
    change j = cell x 0 t i at e
    unfold cell at e
    omega
  · apply he.between hg
    intro j hj _
    unfold afterTmp basePtr loc at hx
    exact write_ne (by change x ≤ j at hj;omega) ..
  · intro j hj
    have hl := C.length hg.ready.records
    have hk := C.length hg.ready.tracks.nodup
    have h0 := hx
    unfold afterTmp basePtr loc at h0
    rw [write_ne (by omega : j ≠ 57)]
    apply ha
    rintro (e|⟨t,i,hi,e⟩)
    · omega
    · have hlt := below (a := x) (o := 0) hl hk hi
      change j = cell x 0 t i at e
      omega

theorem Payload.push_stable (p : Payload C c 0 o m) (hg : Legal C r A c)
    (h : Below x m n) (hx : afterTmp C.N C.R ≤ x) : Payload C c 0 o n := by
  apply p.copy
  intro t i hi
  have hl := below (a := 0) (o := o) (C.length hg.ready.records)
    (C.length hg.ready.tracks.nodup) hi
  apply h _ (by unfold afterTmp at hx;omega)
  · exact (separate (o := o) (b := false) hx hi (by decide : 51 ≤ 51) (by decide)).symm
  · exact (separate (o := o) (b := false) hx hi (by decide : 51 ≤ 57) (by decide)).symm

theorem Payload.saved (p : Payload C c a 0 m) (hg : Legal C r A c)
    (h : Below x m n) (hx : afterTmp C.N C.R ≤ a) (ha : a+basePtr C.N C.R ≤ x) :
    Payload C c a 0 n := by
  apply p.between hg
  intro j hj hi
  unfold afterTmp basePtr loc at hx
  exact h _ (hi.trans_le ha) (by omega) (by omega)

end Frames
end DSA.RAM.Grouping
