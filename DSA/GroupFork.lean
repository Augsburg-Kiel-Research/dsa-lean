/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupRoutes

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}
 {v : Mem} {M x y w c : ℕ} {probe : Cmd} {tag : ι ↪ ℕ} {u : ι} {xs : List ι} {α β p q : ℚ} {b r e f g : ℕ} {ys : List ι} {test : Exact.Guard} {pred : ι → Bool} {lo hi : ℕ}
open DSA.Box (active)

structure Column (m : Mem) (d r : ℕ) (tag : ι ↪ ℕ) (xs : List ι) : Prop where
  len : m r = xs.length
  arr : ArrayOf m d tag xs

theorem Kept.column (h : Kept m d r k tag xs n) :
    Column n d r tag xs := ⟨h.len,h.out⟩

theorem Column.keep (h : Column m a b tag xs) (l : Lane a b d r)
    (hr : Area (Pass d r k) m n) : Column n a b tag xs :=
  ⟨(hr _ (Pass.reg l.size l.away l.away' l.other)).trans h.len,
    h.arr.keep hr (fun i _ => Pass.col l.src l.dst l.sep l.top i _)⟩

def route := cohortAt ▷ leftOf ▷ rightOf

def RouteArea (k i : ℕ) := Pass 6 13 k i ∨ Pass 17 44 k i ∨ Pass 18 45 k i

theorem route_spec (I : Words) (h : Source X tag xs w B 16 43 m)
    (hc : Code w p (m 38)) :
    let zs := xs.filter (fun i => !(active X p i))
    ∃ n, Runs B I route m n (19*xs.length+9) ∧ Area (RouteArea xs.length) m n ∧
      Column n 6 13 tag (xs.filter (active X p)) ∧
      Column n 17 44 tag (zs.filter (firstSide X p)) ∧
      Column n 18 45 tag (zs.filter (fun i => !(firstSide X p i))) := by
  obtain ⟨u,hu,ha⟩ := cohortAt_spec I h hc
  have h' := h.keep (by constructor <;> decide) (by decide) ha.area
  have hc' : Code w p (u 38) := by
    rw [ha.area 38 (Pass.reg (by decide) (by decide) (by decide) (by decide))]; exact hc
  obtain ⟨v,hv,hb⟩ := leftOf_spec I h' hc'
  have h'' := h'.keep (by constructor <;> decide) (by decide) hb.area
  have hc'' : Code w p (v 38) := by
    rw [hb.area 38 (Pass.reg (by decide) (by decide) (by decide) (by decide))];exact hc'
  obtain ⟨z,hz,hd⟩ := rightOf_spec I h'' hc''
  have hs := hu.seq (hv.seq hz)
  have he := (ha.column.keep (by constructor <;> decide) hb.area).keep
    (by constructor <;> decide) hd.area
  have hf := hb.column.keep (by constructor <;> decide) hd.area
  refine ⟨z,hs.weaken (by unfold selectCost;omega),?_,he,?_,?_⟩
  · intro j hj
    unfold RouteArea at hj
    rw [hd.area j (fun h => hj (.inr (.inr h))),hb.area j (fun h => hj (.inr (.inl h))),
      ha.area j (fun h => hj (.inl h))]
  · rw [List.filter_filter]
    simpa only [Bool.and_comm] using hf
  · rw [List.filter_filter]
    simpa only [Bool.and_comm] using hd.column

end DSA.RAM.Grouping
