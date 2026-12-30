/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupMeasure

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}
 {v : Mem} {M x y w c : ℕ} {probe : Cmd} {tag : ι ↪ ℕ} {u : ι} {xs : List ι} {α β p q : ℚ}

def query := zero 36 ▷ scan 37 (reg 34) addIfSeen

theorem Changes.query_spec (I : Words) (h : Changes X tag α xs s w B m)
    (hx : Code w p (m 35)) :
    ∃ n, Runs B I query m n (7*xs.length+3) ∧ Writes 36 37 m n ∧
      Code s (measured X α p xs) (n 36) := by
  let P (i : ℕ) (u : Mem) := u 37 = i ∧ Writes 36 37 m u ∧
    Code s (measured X α p (xs.take i)) (u 36)
  have hc := (lit (B := B) (I := I) (m := m) 0).assign 36 (Nat.zero_le B)
  have init : P 0 (write (write m 36 0) 37 0) := by
    refine ⟨write_eq ..,((Writes.refl m 36 37).set _ le_rfl (by decide)).set _ (by decide)
      le_rfl,?_⟩
    rw [write_ne (by decide : 36 ≠ 37),write_eq,List.take_zero]
    simpa [measured] using Code.zero s
  have bound (i : ℕ) (_ : i ≤ xs.length) (u : Mem) (hu : P i u) :
      u 37 = i ∧ Term B I u (reg 34) xs.length :=
    ⟨hu.1,register ((hu.2.1 34 (by omega)).trans h.count)⟩
  have body (j : ℕ) (hj : j < xs.length) (u : Mem) (hu : P j u) :
      ∃ v, Runs B I addIfSeen u v 5 ∧ v 37 = j ∧ P (j+1) (write v 37 (j+1)) := by
    have hu' := h.keep (hu.2.1.widen (by decide) (by decide))
    have hg : Code w p (u 35) := by rw [hu.2.1 _ (by omega)]; exact hx
    obtain ⟨v,hv,he,hl⟩ := hu'.update I hu.1 hj hg hu.2.2
    have hw := hu.2.1.trans (he.widen le_rfl (by decide))
    refine ⟨v,hv,(he 37 (by omega)).trans hu.1,write_eq ..,hw.set _ (by decide) le_rfl,?_⟩
    rw [write_ne (by decide : 36 ≠ 37)]
    exact hl
  obtain ⟨v,hv,_,hw,hl⟩ := scanning P bound h.short body init
  rw [List.take_length] at hl
  have hr := hc.seq hv
  exact ⟨v,hr.weaken (by ring_nf;omega),hw,hl⟩

end DSA.RAM.Grouping
