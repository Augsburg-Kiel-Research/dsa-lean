/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupRestore

@[expose] public section

namespace DSA.RAM.Grouping.Bridge
open Exact Exact.Term AuxCatalogue
open scoped DSA.RAM.Block

variable {B a b k l d i j y x q w : ℕ} {m n t v : Mem} {I : Words}
    {ι : Type} {D : AuxCatalogue.Data ι B} {p : D.Group} {xs : List ι}

def atVector (a k j : ℕ) := a+256+j*(k+1)
def position (j : ℕ) := reg 96 + E.lit 256 + E.lit j * (reg 17 + E.lit 1)
def inquiry (d : ℕ) := E.get (addr d (.get (addr 15 (reg 16 + reg 51))))
def collect (d j : ℕ) :=
  set (position j) (reg 17) ▷ transfer (reg 17) (position j + E.lit 1 + reg 51) (inquiry d)

def values (D : AuxCatalogue.Data ι B) (xs : List ι) (m : Mem) (d : ℕ) :=
  xs.map (fun i => m (loc d (D.tag i)))

structure PlacedAt (n : Mem) (a : ℕ) (xs : List ℕ) : Prop where
  len : n a = xs.length
  elems : ∀ i (hi : i < xs.length), n (a+1+i) = xs[i]

structure Local (D : AuxCatalogue.Data ι B) (xs : List ι) (m : Mem) (l : ℕ) : Prop where
  mem : Small B m
  space : 256 ≤ D.a
  site : m 96 = D.a
  first : m 16 = l
  count : m 17 = xs.length
  ids : Slice D m l xs
  range : l+xs.length ≤ D.xs.length

def Reads (a : ℕ) (m n : Mem) := ∀ j < a, j ≠ 51 → n j = m j

theorem Reads.reg (g : Reads D.a m n) (i : ℕ) (h : i < 128) (he : i ≠ 51) :
    n i = m i := g i (h.trans_le D.low_addr) he

theorem Reads.col (g : Reads D.a m n) (d : ℕ) (hd : d < 32)
    (hi : i < D.n) : n (loc d i) = m (loc d i) :=
  g _ (D.before hd hi) (by unfold loc;omega)

theorem Reads.next (g : Reads a m n) (ha : a ≤ b) (h : Area (patch b k) n t) :
    Reads a m t :=
  fun i hi hu => (h _ (by unfold patch;omega)).trans (g i hi hu)

theorem Local.pos (h : Local D xs m l) (g : Reads D.a m n) (I : Words) (j : ℕ) :
    Term B I n (position j) (atVector D.a xs.length j) :=
  ((register ((g.reg 96 (by decide) (by decide)).trans h.site)).add (lit 256)).add
    ((lit j).mul ((register ((g.reg 17 (by decide) (by decide)).trans h.count)).add (lit 1)))

theorem Local.read (h : Local D xs m l) (g : Reads D.a m n) (I : Words) (d : ℕ)
    (hd : d < 32) (hi : i < xs.length) (he : n 51 = i) :
    Term B I n (inquiry d) (m (loc d (D.tag xs[i]))) := by
  have hl := register (B := B) (I := I) ((g.reg 16 (by decide) (by decide)).trans h.first)
  have hc : l+i < D.n := by have := D.len;have := h.range;omega
  have hv := (at_loc (hl.add (register he)) 15).get ((g.col 15 (by decide) hc).trans (h.ids i hi))
  exact (at_loc hv d).get (g.col d hd (D.tags _))

theorem Local.one (h : Local D xs m l) (g : Reads D.a m n) (I : Words) (d j : ℕ)
    (hd : d < 32 := by decide) (ff : Fit (position j) := by decide)
    (fg : Fit (position j + E.lit 1 + reg 51) := by decide) (fe : Fit (inquiry d) := by decide) :
    let a := atVector D.a xs.length j
    ∃ t, Runs B I (collect d j) n t (3*xs.length+3) ∧
      Area (patch a (xs.length+1)) n t ∧ PlacedAt t a (values D xs m d) := by
  let a := atVector D.a xs.length j
  let z := write n a xs.length
  let F (i : ℕ) := a+1+i
  let G (i : ℕ) := (values D xs m d)[i]?.getD 0
  have ha : D.a ≤ a := by unfold a atVector;omega
  have hh := D.low_addr
  have hk : xs.length ≤ B := h.count ▸ h.mem 17
  have hn := register (I := I) (B := B) ((g.reg 17 (by decide) (by decide)).trans h.count)
  have hu := (h.pos g I j).save hn hk ff (by decide)
  have hg (i : ℕ) (hi : i < xs.length) : G i = m (loc d (D.tag xs[i])) := by
    simp [G,values,List.getElem?_eq_getElem hi]
  have area {u : Mem} (hp : Area (moved F xs.length) z u) :
      Area (patch a (xs.length+1)) n u := by
    intro i hi
    rw [hp i,show z = write n a xs.length from rfl,write_ne (by unfold patch at hi;omega : i ≠ a)]
    rintro (rfl|⟨j,hj,e⟩)
    · exact hi (.inl rfl)
    · unfold F at e;unfold patch at hi;omega
  have hf : Function.Injective F := fun _ _ e => Nat.add_left_cancel e
  obtain ⟨t,ht,hs⟩ := transfer_spec (m := z) B I F G hf (by unfold F;intros;omega) hk
    (fun i hi => (hg i hi).trans_le (h.mem _))
    (fun _ e => register (((g.next ha (area e)).reg 17 (by decide) (by decide)).trans h.count))
    (fun _ e i hi hc => ⟨(((h.pos (g.next ha (area e)) I j).add (lit 1)).add (register hc)),
      (h.read (g.next ha (area e)) I d hd hi hc).eq (hg i hi).symm⟩)
    (by decide) fg fe
  have hr := hu.seq ht
  refine ⟨t,hr.weaken (by omega),area hs.area,?_,?_⟩
  · have ea : ¬ moved F xs.length a := by
      rintro (e|⟨i,hi,e⟩) <;> unfold F at * <;> omega
    exact (hs.area a ea).trans ((write_eq ..).trans (List.length_map _).symm)
  · intro i hi
    have hh : i < xs.length := by simpa [values] using hi
    exact (hs.exact i hh).trans (by simp [G,List.getElem?_eq_getElem hi])

end DSA.RAM.Grouping.Bridge
