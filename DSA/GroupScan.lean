/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupStep

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}

variable {tag : ι ↪ ℕ} {u : ι} {v : Mem} {N R : ℕ} {xs : List ι}
variable [DecidableEq ι] {f : ι → ℕ} {old : ℕ → ℚ}

def fitPass := scan 6 (reg 5) pickFit

def passCost (R n : ℕ) := 2+n*(2*R+11)

theorem fitPass_spec (I : Words) (h : Board s τ tag ⟨k,f,old⟩ m) (hg : Feed X s N B tag xs m)
    (hs : 0 < s) (ht : ∀ i, X.height i ≤ τ^18) (hn : N ≤ B)
    (hb : (place X τ k f old xs).count ≤ R) (hR : R < B)
    (ha : m 0 ≤ B) (hx : xs.length ≤ B) :
    ∃ n, Runs B I fitPass m n (passCost R xs.length) ∧ Preserved R N m n ∧
      Board s τ tag (place X τ k f old xs) n := by
  let T (i : ℕ) := place X τ k f old (xs.drop (xs.length-i))
  let P (i : ℕ) (u : Mem) := u 6 = i ∧ Preserved R N m u ∧ Board s τ tag (T i) u
  have bound (j : ℕ) (_ : j ≤ xs.length) (u : Mem) (hu : P j u) :
      u 6 = j ∧ Term B I u (reg 5) xs.length :=
    ⟨hu.1,register (hg.keep hu.2.1).length⟩
  have init : P 0 (write m 6 0) := by
    refine ⟨write_eq ..,Preserved.step (m := m) (n := m) (fun _ _ => rfl) _,?_⟩
    simp only [T,Nat.sub_zero,List.drop_length,place]
    exact h.write_tmp (by decide) (by decide) _
  have body (j : ℕ) (hj : j < xs.length) (u : Mem) (hu : P j u) :
      ∃ v, Runs B I pickFit u v (2*R+9) ∧ v 6 = j ∧ P (j+1) (write v 6 (j+1)) := by
    have hc : (T j).count ≤ R := (count_drop ..).trans hb
    let l := xs.length-(j+1)
    have hl : l < xs.length := by unfold l;omega
    obtain ⟨v,hv,he,hp,hd⟩ := pickFit_spec I hu.2.2 (hg.keep hu.2.1) hs
      (ht xs[l]) hn hc hR (hu.2.1.cap.trans_le ha) hj hu.1 rfl
    refine ⟨v,hv,he,write_eq ..,(hu.2.1.trans hp).step _,?_⟩
    unfold T
    rw [List.drop_eq_getElem_cons hl,show l+1=xs.length-j by unfold l;omega,place]
    exact hd.write_tmp (by decide) (by decide) _
  obtain ⟨n,hr,_,hp,hd⟩ := scanning P bound hx body init
  refine ⟨n,hr.weaken ?_,hp,?_⟩
  · unfold passCost
    rw [show 2*R+9+1+1 = 2*R+11 by omega]
    omega
  · simpa only [T,Nat.sub_self,List.drop_zero] using hd

end DSA.RAM.Grouping
