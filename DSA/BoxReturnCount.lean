/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMReturn

@[expose] public section

/-!
# Reading the number of auxiliary groups

Every component is nonempty, including when no condition on the
coloring is imposed. Thus the group number in the final triple
counts all groups. The empty stream has a separate zero branch.
-/
namespace DSA.RAM.UnitHeap.Recovery
open Exact Exact.Term
open Box.Fast (Arrivals layers components_spec Located)
variable {B a b K : ℕ} {m : Mem} {X : Instance ℕ} {f : ℕ → ℕ}
    {xs ys : List ℕ} {ps : Located ℕ}

theorem layer_nonempty (h : Arrivals X xs) (hy : ys ∈ layers X b f K xs) : ys ≠ [] := by
  induction K generalizing xs with
  | zero => simp [layers] at hy
  | succ k ih =>
    rw [layers] at hy
    rcases List.mem_append.mp hy with ht|ht
    · exact (components_spec (List.Pairwise.filter _ h)).nonempty _ ht
    · exact ih (List.Pairwise.filter _ h) ht

theorem auxiliary_nonempty (X : Instance ℕ) (b K : ℕ) (f : ℕ → ℕ) (xs : List ℕ) :
    ∀ g ∈ auxiliaryGroups X b f K xs, g ≠ [] := by
  intro g hg
  obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hg
  have hn := layer_nonempty (b:=b) (f:=f) (K:=K) (Box.Fast.arrivals X xs) hy
  simp [Box.Fast.bundle,hn]

theorem triple_tail (g : List (ℕ × ℕ)) (hg : g ≠ []) (a : ℕ) :
    ∃ (pre : List ℕ) (r : ℕ), (g.flatMap fun p => [p.1,a,p.2]) = pre ++ [a,r] := by
  induction g with
  | nil => contradiction
  | cons p g ih =>
    by_cases h : g = []
    · subst g
      exact ⟨[p.1],p.2,rfl⟩
    obtain ⟨pre,r,he⟩ := ih h
    exact ⟨[p.1,a,p.2] ++ pre,r,by rw [List.flatMap_cons,he,List.append_assoc]⟩

theorem code_tail (h : ∀ g ∈ ps, g ≠ []) (hn : ps ≠ []) (a : ℕ) :
    ∃ (pre : List ℕ) (r : ℕ), unitCode a ps = pre ++ [a + ps.length - 1,r] := by
  induction ps generalizing a with
  | nil => contradiction
  | cons g ps ih =>
    by_cases ht : ps = []
    · subst ps
      obtain ⟨pre,r,he⟩ := triple_tail g (h g List.mem_cons_self) a
      exact ⟨pre,r,by simp [unitCode,he]⟩
    obtain ⟨pre,r,he⟩ := ih (fun _ hg => h _ (List.mem_cons_of_mem _ hg)) ht (a+1)
    refine ⟨(g.flatMap fun p => [p.1,a,p.2]) ++ pre,r,?_⟩
    rw [unitCode,he,List.length_cons,List.append_assoc,
      show a+1+ps.length-1 = a+(ps.length+1)-1 by omega]

def countGroups := branch .less (length 169) (.lit 1) (set (.lit 170) (.lit 0))
  (set (.lit 170) (entry 169 (length 169 - E.lit 2)))

theorem count_code (h : ∀ g ∈ ps, g ≠ [])
    (hx : Buffer B m 169 (unitCode 1 ps)) (I : Words) :
    Produces B I countGroups m 8 (dest 170) (fun u => u 170 = ps.length) := by
  have hv := hx.toVector
  have hl := hv.length (B:=B) (I:=I)
  refine (Produces.branch (n:=1) (hl.lt (lit 1)) ?_ ?_).relax
    (by decide) (fun _ hi => hi)
  · intro hm
    have he : ps = [] := by
      by_contra hn
      obtain ⟨pre,r,he⟩ := code_tail h hn 1
      rw [he,List.length_append] at hm
      simp at hm
    subst ps
    exact scalar (lit 0) (Nat.zero_le B)
  · intro hm
    have hn : ps ≠ [] := fun he => hm (by rw [he];decide)
    obtain ⟨pre,r,he⟩ := code_tail h hn 1
    rw [show 1+ps.length-1 = ps.length by omega] at he
    rw [he] at hv hl hx
    have ht := (hl.sub (lit 2) (by simp)).eq
      (show (pre++[ps.length,r]).length-2 = pre.length by simp)
    have hu := hv.entry ht (by simp)
    rw [List.getElem_append_right le_rfl] at hu
    simp only [Nat.sub_self,List.getElem_cons_zero] at hu
    exact scalar hu (hx.bound _ (by simp))

theorem count_spec (X : Instance ℕ) (b K : ℕ) (f : ℕ → ℕ) (xs : List ℕ)
    (hx : Buffer B m 169 (unitCode 1 (auxiliaryGroups X b f K xs))) (I : Words) :
    Produces B I countGroups m 8 (dest 170)
      (fun u => u 170 = (auxiliaryGroups X b f K xs).length) :=
  count_code (auxiliary_nonempty X b K f xs) hx I

end DSA.RAM.UnitHeap.Recovery
