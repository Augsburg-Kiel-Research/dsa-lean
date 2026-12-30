/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupArea

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}
 {v : Mem} {M x y w c : ℕ} {probe : Cmd} {tag : ι ↪ ℕ} {u : ι} {xs : List ι} {α β p q : ℚ} {b r e f g : ℕ} {ys : List ι} {test : Exact.Guard} {pred : ι → Bool}

def current (a : ℕ) := E.get (addr a (reg 41))
def pushLabel (d r : ℕ) := set (addr d (reg r)) (reg 42) ▷ inc r
def chooseLabel (a d r : ℕ) (g : Guard) :=
  set (.lit 42) (current a) ▷ g (pushLabel d r) .skip

structure Lane (a b d r : ℕ) : Prop where
  src : a < 32
  dst : d < 32
  sep : a ≠ d
  size : b < 128
  away : b ≠ 41
  away' : b ≠ 42
  other : b ≠ r
  top : r < 128
  head : r ≠ 41
  head' : r ≠ 42
  read : Fit (current a)
  input : Fit (reg b)
  store : Fit (addr d (reg r))
  add : Fit (reg r + E.lit 1)
  cell : Fit (.lit r)

structure Kept (m : Mem) (d r k : ℕ) (tag : ι ↪ ℕ) (ys : List ι) (n : Mem) : Prop where
  area : Area (Pass d r k) m n
  len : n r = ys.length
  out : ArrayOf n d tag ys

theorem Kept.step (h : Kept m d r k tag ys n) (hr : r ≠ 41) (x : ℕ) :
    Kept m d r k tag ys (write n 41 x) :=
  ⟨h.area.set _ (Or.inl rfl),(write_ne hr ..).trans h.len,h.out.set (by decide) _⟩

theorem Kept.push (I : Words) (h : Kept m d r k tag ys n)
    (l : Lane a b d r) (ht : n 42 = tag u) (hv : tag u ≤ B) (hl : ys.length < k) (hb : k ≤ B) :
    ∃ v, Runs B I (pushLabel d r) n v 2 ∧ Kept m d r k tag (ys++[u]) v ∧ v 41 = n 41 := by
  have hr := (at_loc (register (B := B) (I := I) h.len) d).save (register ht) hv l.store (by decide)
  have he := bump (B := B) (I := I)
    ((write_ne (by have := l.top; unfold loc;omega : r ≠ loc d ys.length) n (tag u)).trans h.len)
    (hl.trans_le hb) l.add l.cell
  have hh := hr.seq he
  refine ⟨_,hh,⟨?_,?_,(h.out.push u).set l.top _⟩,?_⟩
  · have hs : Pass d r k (loc d ys.length) := Or.inr (Or.inr (Or.inr ⟨_,hl,rfl⟩))
    exact (h.area.set _ hs).set _ (Or.inr (Or.inr (Or.inl rfl)))
  · rw [write_eq,List.length_append,List.length_singleton]
  · rw [write_ne l.head.symm,write_ne (by unfold loc;omega : 41 ≠ loc d ys.length)]

def Decides (B : ℕ) (I : Words) (m : Mem) (tag : ι ↪ ℕ) (xs : List ι)
    (d r : ℕ) (test : Guard) (pred : ι → Bool) (c : ℕ) :=
  ∀ n, Area (Pass d r xs.length) m n → ∀ u ∈ xs, n 42 = tag u →
    Checks B I n test (pred u = true) c

theorem Kept.choose (I : Words) (h : Kept m d r xs.length tag ys n)
    (l : Lane a b d r) (ht : n 41 = i) (hi : i < xs.length)
    (hu : m (loc a i) = tag xs[i]) (hv : tag xs[i] ≤ B)
    (hl : ys.length ≤ i) (hb : xs.length ≤ B)
    (hc : Decides B I m tag xs d r test pred c) :
    ∃ v, Runs B I (chooseLabel a d r test) n v (1+(c+2)) ∧ v 41 = i ∧
      Kept m d r xs.length tag (ys ++ [xs[i]].filter pred) v := by
  have hlabel := (h.area _ (Pass.col l.src l.dst l.sep l.top i _)).trans hu
  have he := ((at_loc (register (B := B) (I := I) ht) a).get hlabel).assign 42 hv l.read (by decide)
  let t := write n 42 (tag xs[i])
  have hn : Kept m d r xs.length tag ys t :=
    ⟨h.area.set _ (Or.inr (Or.inl rfl)),(write_ne l.head' ..).trans h.len,h.out.set (by decide) _⟩
  have ht' : t 41 = i := (write_ne (by decide : 41 ≠ 42) ..).trans ht
  have hg := hc t hn.area _ (List.getElem_mem hi) (write_eq ..)
  by_cases hp : pred xs[i] = true
  · obtain ⟨v,hv',hs,ho⟩ := hn.push I l (write_eq ..) hv (hl.trans_lt hi) hb
    have hh := he.seq (hg.use (d := .skip) hp hv')
    simp only [List.filter_cons,hp,↓reduceIte,List.filter_nil]
    exact ⟨v,hh,ho.trans ht',hs⟩
  · have hh := he.seq (hg.miss (c := pushLabel d r) hp
      ((Runs.skip _ _ _).weaken (by decide : 0 ≤ 2)))
    simp only [List.filter_cons,hp,Bool.false_eq_true,↓reduceIte,List.filter_nil,List.append_nil]
    exact ⟨t,hh,ht',hn⟩

end DSA.RAM.Grouping
