/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupInvoke

@[expose] public section

namespace DSA.RAM.Grouping.Bridge
open Exact Exact.Term AuxCatalogue
open scoped DSA.RAM.Block

variable {B a b k l d i j y x q w : ℕ} {m n t v : Mem} {I : Words}
    {ι : Type} {D : AuxCatalogue.Data ι B} {p : D.Group} {xs : List ι}

open UnitHeap.Multi
variable {c : Cmd}

variable {ys zs : List ℕ} {num den : ℕ → ℕ} {u : Mem}

/-- Relocate the answer before restoring the old header. This also covers
a controller that returns a view into an existing input vector. -/
def cache := transfer (UnitHeap.length 224) (reg 0 + reg 51) (UnitHeap.entry 224 (reg 51))

def At (n : Mem) (a : ℕ) (ys : List ℕ) := ∀ i (hi : i < ys.length), n (a+i) = ys[i]

theorem cache_spec (ha : 256 ≤ D.a) (h : Ready D m n k)
    (hv : UnitHeap.Vector n 224 ys) (hl : ys.length = 3*k)
    (hn : Small B n) (I : Words) :
    ∃ t, Runs B I cache n t (3*ys.length+2) ∧ Window D m t ∧
      t 128 = D.a + 256 ∧ t 0 = n 0 ∧ At t (n 0) ys := by
  let F (i : ℕ) := n 0+i
  let G (i : ℕ) := ys[i]?.getD 0
  have hh := h.top
  have hu := h.room
  have h₀ := hv.view.lo
  have h₁ := hv.view.hi
  have read (i : ℕ) (hi : i < ys.length) : G i = n (n 224+1+i) := by
    rw [hv.view.data i hi];simp [G,List.getElem?_eq_getElem hi]
  have low {t : Mem} (g : Area (moved F ys.length) n t) (i : ℕ)
      (hi : i < n 0) (he : i ≠ 51) : t i = n i := by
    refine g _ ?_
    rintro (e|⟨j,hj,e⟩) <;> unfold F at * <;> omega
  have height (t) (g : Area (moved F ys.length) n t) :
      Term B I t (UnitHeap.length 224) ys.length :=
    (register (low g 224 (by omega) (by decide))).get
      ((low g _ (by omega) (by omega)).trans hv.view.size)
  have body (t) (g : Area (moved F ys.length) n t) (i : ℕ) (hi : i < ys.length) (e : t 51 = i) :
      Term B I t (reg 0 + reg 51) (F i) ∧ Term B I t (UnitHeap.entry 224 (reg 51)) (G i) := by
    refine ⟨(register (low g 0 (by omega) (by decide))).add (register e),?_⟩
    exact (((register (low g 224 (by omega) (by decide))).add (lit 1)).add (register e)).get
      ((low g _ (by omega) (by omega)).trans (read i hi).symm)
  obtain ⟨t,hr,ht⟩ := transfer_spec B I F G (fun _ _ => Nat.add_left_cancel)
    (by intro i;unfold F;omega) (by omega : ys.length ≤ B)
    (fun i hi => by rw [read i hi];exact hn _) height body
  refine ⟨_,hr,⟨fun i hi hj => (low ht.area _ (by omega) (by omega)).trans (h.low i hi hj),?_,
    h.backup.keep (fun i hi hj => low ht.area i (by omega) (by omega))⟩,
    (low ht.area 128 (by omega) (by decide)).trans h.addr,low ht.area 0 (by omega) (by decide),?_⟩
  · intro j hj
    refine (ht.area _ ?_).trans (h.high _ hj)
    rintro (e|⟨i,hi,e⟩) <;> unfold F at * <;> omega
  · intro i hi
    simpa [F,G,List.getElem?_eq_getElem hi] using ht.exact i hi

def recover := set (.lit 96) (reg 128 - E.lit 256) ▷ set (reg 96 + E.lit 51) (reg 0) ▷ restore

structure Returned (D : AuxCatalogue.Data ι B) (m t : Mem) (a : ℕ) (ys : List ℕ) : Prop where
  low : Reads D.a m t
  high : ∀ i, B ≤ i → t i = m i
  pointer : t (D.a+51) = a
  data : At t a ys

theorem recover_spec (ha : 256 ≤ D.a) (hm : Small B m) (hp : m 96 = D.a) (h : Window D m n)
    (h₁ : n 128 = D.a+256) (h₀ : n 0 = a) (ht : D.a+256 ≤ a) (hb : a ≤ B)
    (hv : At n a ys) (I : Words) :
    ∃ t, Runs B I recover n t 1028 ∧ Returned D m t a ys := by
  let v := write n 96 D.a
  let u := write v (D.a+51) a
  have hx : v 96 = D.a := write_eq ..
  have h₀' : v 0 = a := (write_ne (by decide) ..).trans h₀
  have h₁' : u 96 = D.a := (write_ne (by omega) ..).trans hx
  have hu := ((register (B:=B) (I:=I) h₁).sub (lit 256) (by omega)).eq (Nat.add_sub_cancel ..)
  have hr := hu.assign 96 (by omega)
  have hg := ((register (I:=I) hx).add (lit 51)).save (register h₀') hb
  obtain ⟨t,he,hi,hl⟩ := restore_spec ha hm hp
    ((h.backup.header ha (by decide : 96 < 256) D.a).spare a) I h₁'
  have hc := hr.seq (hg.seq he)
  refine ⟨_,hc,?_,?_,(hi _ (by omega)).trans (write_eq ..),?_⟩
  · intro i hia hne
    by_cases hj : i < 256
    · exact hl _ hj hne
    rw [hi _ (by omega),write_ne (by omega),write_ne (by omega),h.low _ (by omega) hia]
  · intro i hia
    rw [hi _ (by omega),write_ne (by omega),write_ne (by omega),h.high _ hia]
  · intro i hia
    rw [hi _ (by omega),write_ne (by omega),write_ne (by omega),hv _ hia]

end DSA.RAM.Grouping.Bridge
