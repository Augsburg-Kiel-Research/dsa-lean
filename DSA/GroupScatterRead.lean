/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupScatter

@[expose] public section

namespace DSA.RAM.Grouping.Bridge
open Exact Exact.Term AuxCatalogue
open scoped DSA.RAM.Block

variable {B a b k l d i j y x q w : ℕ} {m n t v : Mem} {I : Words}
    {ι : Type} {D : AuxCatalogue.Data ι B} {p : D.Group} {xs : List ι}

open UnitHeap.Multi
variable {c : Cmd}

variable {ys zs : List ℕ} {num den : ℕ → ℕ} {u : Mem}
variable {f : ℕ → ℕ}

structure Source (p : D.Group) (zs ys : List ℕ) (l a : ℕ) (m : Mem) : Prop where
  order : Order p zs
  start : m 16 = l
  length : m 17 = zs.length
  base : m 96 = D.a
  pointer : m (D.a+51) = a
  ids : Slice D m l p.members
  data : At m a ys
  range : l+p.members.length ≤ D.xs.length
  addr : D.a ≤ a

theorem source (hl : Local D p.members m l) (h : Returned D m n a ys) (ha : D.a ≤ a)
    (hz : Order p zs) : Source p zs ys l a n := by
  refine ⟨hz,(h.low.reg 16 (by decide) (by decide)).trans hl.first,
    (h.low.reg 17 (by decide) (by decide)).trans (hl.count.trans hz.length.symm),
    (h.low.reg 96 (by decide) (by decide)).trans hl.site,h.pointer,?_,h.data,hl.range,ha⟩
  intro i hi
  have := hl.range; have := D.len
  exact (h.low.col 15 (by decide) (by omega : l+i < D.n)).trans (hl.ids i hi)

theorem Source.keep (h : Source p zs ys l a m) (g : Area (changes p d) m n)
    (hd : d = 10 ∨ d = 11) : Source p zs ys l a n := by
  have hh : d < 32 := by omega
  refine ⟨h.order,(g _ (changes.reg _ _ (by decide) (by decide))).trans h.start,
    (g _ (changes.reg _ _ (by decide) (by decide))).trans h.length,
    (g _ (changes.reg _ _ (by decide) (by decide))).trans h.base,
    (g _ (changes.high _ hh (by omega))).trans h.pointer,?_,?_,h.range,h.addr⟩
  · intro j hj
    exact (g _ (changes.col _ hh (by decide) (by omega) _)).trans (h.ids j hj)
  · intro j hj
    exact (g _ (changes.high _ hh (h.addr.trans (Nat.le_add_right ..)))).trans (h.data j hj)

def ReadAt (zs ys : List ℕ) (j : ℕ) (f : ℕ → ℕ) :=
  ∀ i (hi : i < zs.length), ∃ hv : 3*i+j < ys.length, ys[3*i+j] = f zs[i]

theorem get_num (num den : ℕ → ℕ) (zs : List ℕ) : ReadAt zs (encode num den zs) 1 num :=
  fun i hi => ⟨by rw [code_len];omega,(code_read num den hi).2.1⟩

theorem get_den (num den : ℕ → ℕ) (zs : List ℕ) : ReadAt zs (encode num den zs) 2 den :=
  fun i hi => ⟨by rw [code_len];omega,(code_read num den hi).2.2⟩

theorem get_id (num den : ℕ → ℕ) (zs : List ℕ) : ReadAt zs (encode num den zs) 0 id :=
  fun i hi => ⟨by rw [code_len];omega,(code_read num den hi).1⟩

theorem Source.piece (h : Source p zs ys l a m) (hv : ReadAt zs ys j f)
    (hi : i < zs.length) (he : m 51 = i) : Term B I m (Bridge.piece j) (f zs[i]) := by
  obtain ⟨hl,hh⟩ := hv _ hi
  have hg := ((register (B:=B) (I:=I) h.base).add (lit 51)).get h.pointer
  exact (hg.add (((lit 3).mul (register he)).add (lit j))).get ((h.data _ hl).trans hh)

theorem Source.dest (h : Source p zs ys l a m) (hv : ReadAt zs ys 0 id)
    (hi : i < zs.length) (he : m 51 = i) (d : ℕ) :
    Term B I m (Grouping.addr d (.get (Grouping.addr 15 (reg 16 + Bridge.piece 0)))) (target p zs d i) := by
  have hj : Term B I m (Bridge.piece 0) zs[i] := h.piece hv hi he
  have hh := (at_loc ((register h.start).add hj) 15).get (h.ids _ (h.order.lt hi))
  rw [target,dite_eq_left hi,old_get (h.order.lt hi)]
  exact at_loc hh d

theorem scatter_spec (h : Source p zs ys l a m) (hv : ReadAt zs ys 0 id) (hf : ReadAt zs ys j f)
    (hm : Small B m) (I : Words) (hd : d = 10 ∨ d = 11) (fj : Fit (piece j) := by decide)
    (fa : Fit (addr d (.get (addr 15 (reg 16 + piece 0)))) := by decide) :
    ∃ n, Runs B I (scatter d j) m n (3*zs.length+2) ∧ Area (changes p d) m n ∧
      ∀ i, i < p.members.length → n (loc d (D.tag (old p i))) = f i := by
  let G (i : ℕ) := f (zs[i]?.getD 0)
  have he (i) (hi : i < zs.length) : G i = f zs[i] := by simp [G,List.getElem?_eq_getElem hi]
  have hg (i) (hi : i < zs.length) : G i ≤ B := by
    obtain ⟨hx,hy⟩ := hf i hi
    rw [he i hi,← hy,← h.data _ hx];exact hm _
  have aux {u} (g : Area (moved (target p zs d) zs.length) m u) :=
    h.keep (changed p d g) hd
  obtain ⟨n,hr,ht⟩ := transfer_spec B I (target p zs d) G (h.order.injective d)
    (by intro i;unfold target loc;omega) (h.length ▸ hm 17 : zs.length ≤ B) hg
    (H:=reg 17) (fun u g => register (aux g).length) (fun u g i hi eu =>
      ⟨(aux g).dest hv hi eu d,((aux g).piece hf hi eu).eq (he i hi).symm⟩)
    (by decide) fa fj
  refine ⟨_,hr,changed p d ht.area,?_⟩
  intro i hi
  have hx : i ∈ zs := h.order.mem_iff.mpr (List.mem_range.mpr hi)
  obtain ⟨j,hj,hji⟩ := List.getElem_of_mem hx
  simpa only [target,dite_eq_left hj,he j hj,hji] using ht.exact j hj

end DSA.RAM.Grouping.Bridge
