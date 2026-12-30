/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupFork

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}
 {v : Mem} {M x y w c : ℕ} {probe : Cmd} {tag : ι ↪ ℕ} {u : ι} {xs : List ι} {α β p q : ℚ} {b r e f g : ℕ} {ys : List ι} {test : Exact.Guard} {pred : ι → Bool} {lo hi : ℕ}
open DSA.Box (active)

def routeOld := leftMoves ▷ leftFixed ▷ rightMoves ▷ rightFixed

def OldArea (k i : ℕ) :=
  Pass 20 47 k i ∨ Pass 21 48 k i ∨ Pass 22 49 k i ∨ Pass 23 50 k i

structure Legacy (m : Mem) (X : Instance ι) (tag : ι ↪ ℕ) (xs : List ι) (α p β : ℚ) : Prop where
  left : Column m 20 47 tag (xs.filter (moves X α p))
  leftMass : Column m 21 48 tag (xs.filter (fixed X α p))
  right : Column m 22 49 tag (xs.filter (moves X p β))
  rightMass : Column m 23 50 tag (xs.filter (fixed X p β))

theorem Area.header {z : ℚ} (h : Area (Pass d r k) m n) (hc : Code w z (m i))
    (hi : i < 41) (hr : 41 < r) : Code w z (n i) := by
  rw [h i (Pass.reg (by omega) (by omega) (by omega) (by omega))]
  exact hc

theorem routeOld_spec (I : Words) (h : Source X tag xs w B 19 46 m)
    (hl : Code w α (m 30)) (hr : Code w β (m 31)) (hc : Code w p (m 38)) :
    ∃ n, Runs B I routeOld m n (32*xs.length+12) ∧ Area (OldArea xs.length) m n ∧
      Legacy n X tag xs α p β := by
  obtain ⟨u,hu,ha⟩ := leftMoves_spec I h hl hc
  have h' := h.keep (by constructor <;> decide) (by decide) ha.area
  have hc' := ha.area.header hc (by decide) (by decide)
  have hr' := ha.area.header hr (by decide) (by decide)
  obtain ⟨v,hv,hb⟩ := leftFixed_spec I h' (ha.area.header hl (by decide) (by decide)) hc'
  have h'' := h'.keep (by constructor <;> decide) (by decide) hb.area
  have hc'' := hb.area.header hc' (by decide) (by decide)
  have hr'' := hb.area.header hr' (by decide) (by decide)
  obtain ⟨z,hz,hd⟩ := rightMoves_spec I h'' hc'' hr''
  have h''' := h''.keep (by constructor <;> decide) (by decide) hd.area
  obtain ⟨t,ht,he⟩ := rightFixed_spec I h''' (hd.area.header hc'' (by decide) (by decide))
    (hd.area.header hr'' (by decide) (by decide))
  have hs := hu.seq (hv.seq (hz.seq ht))
  refine ⟨t,hs.weaken (by unfold selectCost;omega),?_,?_,?_,?_,he.column⟩
  · intro j hj
    unfold OldArea at hj
    rw [he.area j (fun h => hj (.inr (.inr (.inr h)))),hd.area j (fun h => hj (.inr (.inr (.inl h)))),
      hb.area j (fun h => hj (.inr (.inl h))),ha.area j (fun h => hj (.inl h))]
  · exact ((ha.column.keep (by constructor <;> decide) hb.area).keep
      (by constructor <;> decide) hd.area).keep (by constructor <;> decide) he.area
  · exact (hb.column.keep (by constructor <;> decide) hd.area).keep
      (by constructor <;> decide) he.area
  · exact hd.column.keep (by constructor <;> decide) he.area

end DSA.RAM.Grouping
