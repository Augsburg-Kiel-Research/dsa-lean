/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupSelect

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}
 {v : Mem} {M x y w c : ℕ} {probe : Cmd} {tag : ι ↪ ℕ} {u : ι} {xs : List ι} {α β p q : ℚ} {b r e f g : ℕ} {ys : List ι} {test : Exact.Guard} {pred : ι → Bool}

def select (a b d r : ℕ) (g : Guard) :=
  zero r ▷ scan 41 (reg b) (chooseLabel a d r g)

def selectCost (n c : ℕ) := n*(c+5)+3

theorem select_spec (I : Words) (l : Lane a b d r)
    (hlen : m b = xs.length) (ha : ArrayOf m a tag xs)
    (ht : ∀ u ∈ xs, tag u ≤ B) (hb : xs.length ≤ B)
    (hc : Decides B I m tag xs d r test pred c) :
    ∃ n, Runs B I (select a b d r test) m n (selectCost xs.length c) ∧
      Kept m d r xs.length tag (xs.filter pred) n := by
  let P (i : ℕ) (u : Mem) := u 41 = i ∧
    Kept m d r xs.length tag ((xs.take i).filter pred) u
  have he := (lit (B := B) (I := I) (m := m) 0).assign r (Nat.zero_le B) (by decide) l.cell
  have hz : Kept m d r xs.length tag [] (write m r 0) :=
    ⟨(Area.refl _ m).set _ (Or.inr (Or.inr (Or.inl rfl))),write_eq ..,by simp [ArrayOf]⟩
  have init : P 0 (write (write m r 0) 41 0) := by
    refine ⟨write_eq ..,?_⟩
    rw [List.take_zero,List.filter_nil]
    exact hz.step l.head 0
  have bound (i : ℕ) (_ : i ≤ xs.length) (v : Mem) (h : P i v) :
      v 41 = i ∧ Term B I v (reg b) xs.length :=
    ⟨h.1,register ((h.2.area _ (Pass.reg l.size l.away l.away' l.other)).trans hlen)⟩
  have body (j : ℕ) (hj : j < xs.length) (u : Mem) (h : P j u) :
      ∃ v, Runs B I (chooseLabel a d r test) u v (1+(c+2)) ∧ v 41 = j ∧
        P (j+1) (write v 41 (j+1)) := by
    have hl := (List.length_filter_le pred (xs.take j)).trans (List.length_take_le j xs)
    obtain ⟨v,hv,ht',hw⟩ := h.2.choose I l h.1 hj (ha _ hj)
      (ht _ (List.getElem_mem hj)) hl hb hc
    refine ⟨v,hv,ht',write_eq ..,?_⟩
    rw [List.take_succ_eq_append_getElem hj,List.filter_append]
    exact hw.step l.head _
  obtain ⟨v,hv,_,hw⟩ := scanning P bound hb body init (fb := l.input)
  rw [List.take_length] at hw
  have hr := he.seq hv
  exact ⟨v,hr.weaken (by unfold selectCost;ring_nf;omega),hw⟩

end DSA.RAM.Grouping
