/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupPush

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

def popRegs (j : ℕ) := entryRegs j ∨ j = 51 ∨ j = 57
def popCols (j : ℕ) := j = 16 ∨ j = 15 ∨ j = 24

omit [Fintype ι] [DecidableEq ι] in
theorem popArea (hl : l ≤ N) (hk : k ≤ N) (h : target 0 l k R j) :
    Zone N R popRegs popCols j := by
  rcases h with rfl|⟨t,i,hi,rfl⟩
  · exact .inl ⟨by decide,.inr (.inl rfl)⟩
  by_cases ht : t < 5
  · have hi' : i = 0 := by rw [at_one ht] at hi;omega
    subst i
    exact .inl ((by unfold popRegs entryRegs;decide : ∀ t : Fin 8, t < 5 →
      cell 0 0 t 0 < 128 ∧ popRegs (cell 0 0 t 0)) t ht)
  · have hi' := hi.trans_le (width_le hl hk t)
    have hs : i < slots N R := by unfold slots;omega
    have hh : t = 5 ∨ t = 6 ∨ t = 7 :=
      (by decide : ∀ t : Fin 8, ¬t < 5 → t = 5 ∨ t = 6 ∨ t = 7) t ht
    rcases hh with rfl|rfl|rfl
    · exact .inr (.inl ⟨16,by decide,by unfold popCols;decide,i,hs,origin 0 5 16 i⟩)
    · exact .inr (.inl ⟨15,by decide,by unfold popCols;decide,i,hs,origin 0 6 15 i⟩)
    · exact .inr (.inl ⟨24,by decide,by unfold popCols;decide,i,hs,origin 0 7 24 i⟩)

theorem popping (p : Payload C c x 0 m) (hg : Legal C r A c)
    (hm : Small B m) (hv : Exact.Valid B I) (hx : afterTmp C.N C.R ≤ x)
    (hp : m 57 = x+basePtr C.N C.R) (hr : m 52 = C.R+1) (hs : m 96 = basePtr C.N C.R)
    (he : RowsAt C c m) :
    ∃ n, Runs B I pop m n (fee C.R c) ∧ Preserves C.N C.R popRegs popCols m n ∧
      n 57 = x ∧ Loaded C c n := by
  have hb : x ≤ B := (Nat.le_add_right _ _).trans (hp ▸ hm 57)
  have hc := (((register (B := B) (I := I) hp).sub (register hs)
    (Nat.le_add_left _ _)).eq (Nat.add_sub_cancel _ _)).assign 57 hb
  have pd : Payload C c x 0 (write m 57 x) := by
    apply p.between hg
    intro j hj _
    unfold afterTmp basePtr loc at hx
    exact write_ne (by omega) ..
  obtain ⟨v,hu,ha,hv'⟩ := Payload.move (b := false) (x := x) pd hg
    (remains_small hc hv hm) hv hx (write_eq ..) ((write_ne (by decide) ..).trans hr)
  have ht := hc.seq hu
  have hm' : Preserves C.N C.R popRegs popCols m v :=
    Area.trans ((Area.refl _ m).set _ (Or.inl ⟨by decide,Or.inr (Or.inr rfl)⟩))
      (ha.mono fun _ h => popArea (C.length hg.ready.records)
        (C.length hg.ready.tracks.nodup) h)
  refine ⟨v,ht.weaken (by unfold fee;omega),hm',?_,hv'.loaded ?_⟩
  · exact (ha _ (untouched hx (by decide) (by decide))).trans (write_eq ..)
  · exact fun i hi => (hm'.col 1 (by decide) (by unfold popCols;decide)
      (small_slot (C.tags i) _)).trans (he i hi)

end Frames
end DSA.RAM.Grouping
