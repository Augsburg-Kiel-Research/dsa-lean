/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupStock

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}
 {v : Mem} {M x y w c : ℕ} {probe : Cmd} {tag : ι ↪ ℕ} {u : ι} {xs : List ι} {α β p q : ℚ} {b r e g : ℕ} {ys : List ι} {f : ι → ℕ} {mass : ℕ → ℚ}
variable {history : History ι} {R N : ℕ} {P Q : ℕ → Prop} {rs : List ι}

def accumulateBoth := totals 21 48 25 ▷ totals 23 50 26
def TouchBoth (k i : ℕ) := moved (loc 25) k i ∨ moved (loc 26) k i

structure SummaryPair (X : Instance ι) (tag : ι ↪ ℕ) (xs : List ι)
    (f : ι → ℕ) (mass : ℕ → ℚ) (s k : ℕ) (α p β : ℚ) (m : Mem) : Prop where
  left : Column m 20 47 tag (xs.filter (moves X α p))
  right : Column m 22 49 tag (xs.filter (moves X p β))
  leftMass : Vector m 25 k s (collect X f mass (xs.filter (fixed X α p)))
  rightMass : Vector m 26 k s (collect X f mass (xs.filter (fixed X p β)))

theorem accumulateBoth_spec (I : Words) (hv : Exact.Valid B I) (hm : Small B m)
    (h : Stock X tag xs f mass s k B m) (hg : Legacy m X tag xs α p β) :
    ∃ n, Runs B I accumulateBoth m n (2*totalsCost k xs.length) ∧ Area (TouchBoth k) m n ∧
      SummaryPair X tag xs f mass s k α p β n := by
  obtain ⟨u,hu,ha,hl⟩ := totals_spec (d := 25) I hm h.size h.data
    ((h.filter _).loads hg.leftMass) (by constructor <;> decide) (by decide)
  have h' := h.suppress ha (by decide) (by decide) (by decide) (by decide)
  have hcol := hg.rightMass.past ha (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨v,he,hb,hr⟩ := totals_spec (d := 26) I (remains_small hu hv hm) h'.size h'.data
    ((h'.filter _).loads hcol) (by constructor <;> decide) (by decide)
  have hs := hu.seq he
  refine ⟨v,hs.weaken ?_,?_,?_,?_,?_,hr⟩
  · have := List.length_filter_le (fixed X α p) xs
    have := List.length_filter_le (fixed X p β) xs
    unfold totalsCost
    omega
  · exact (ha.mono (Q := TouchBoth k) (fun _ h => .inl h)).trans
      (hb.mono (fun _ h => .inr h))
  · exact (hg.left.past ha (by decide) (by decide) (by decide) (by decide) (by decide)).past
      hb (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact (hg.right.past ha (by decide) (by decide) (by decide) (by decide) (by decide)).past
      hb (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hl.retain hb (fun _ _ => moved.col (by decide) (by decide) (by decide) _ _)

theorem OldArea.reg (k : ℕ) (hi : i < 128) (h1 : i ≠ 41) (h2 : i ≠ 42)
    (h3 : i < 47 ∨ 50 < i) : ¬OldArea k i := by
  rintro (h|h|h|h) <;> exact Pass.reg hi h1 h2 (by omega) h

theorem OldArea.col (k j : ℕ) (hd : d < 32) (he : d < 20 ∨ 23 < d) :
    ¬OldArea k (loc d j) := by
  rintro (h|h|h|h) <;> exact Pass.col hd (by decide) (by omega) (by decide) _ _ h

theorem Stock.routed (h : Stock X tag xs f mass s k B m)
    (ha : Area (OldArea l) m n) : Stock X tag xs f mass s k B n :=
  h.retain ha (OldArea.reg _ (by decide) (by decide) (by decide) (by decide))
    (fun _ _ => OldArea.col _ _ (by decide) (by decide))
    (fun _ _ => OldArea.col _ _ (by decide) (by decide))
    (fun _ _ => OldArea.col _ _ (by decide) (by decide))

end DSA.RAM.Grouping
