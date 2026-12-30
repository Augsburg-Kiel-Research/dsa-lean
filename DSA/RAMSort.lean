/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMInterleave

@[expose] public section

/-!
# An odd-even sorting network for records with rational keys

No artificial endpoints are needed for lists of non-power-of-two length.
-/
namespace DSA.RAM.Network
variable {α : Type} (v : α → ℚ)

def merge : ℕ → List α → List α → List α
  | 0,xs,ys => layer v xs ys
  | k+1,xs,ys =>
    interleave v (merge k (split xs).1 (split ys).1) (merge k (split xs).2 (split ys).2)

def sort : ℕ → List α → List α
  | 0,xs => xs
  | k+1,xs => merge v k (sort k (split xs).1) (sort k (split xs).2)

theorem exchange (a b c d : List α) : ((a++b)++(c++d)).Perm ((a++c)++(b++d)) := by
  have he := ((List.perm_append_comm (l₁ := b) (l₂ := c)).append_right d).append_left a
  simpa only [List.append_assoc] using he

theorem merge_perm (k : ℕ) (xs ys : List α) : (merge v k xs ys).Perm (xs ++ ys) := by
  induction k generalizing xs ys with
  | zero => exact layer_perm _ _ _
  | succ k ih =>
    rw [merge]
    exact (interleave_perm _ _ _).trans (((ih _ _).append (ih _ _)).trans
      ((exchange _ _ _ _).trans ((split_perm xs).append (split_perm ys))))

theorem sort_perm (k : ℕ) (xs : List α) : (sort v k xs).Perm xs := by
  induction k generalizing xs with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    rw [sort]
    exact (merge_perm _ _ _ _).trans (((ih _).append (ih _)).trans (split_perm _))

variable {v} {xs ys : List α} {k : ℕ}

theorem merge_order (hx : ordered v xs) (hy : ordered v ys) (a : xs.length ≤ 2^k)
    (b : ys.length ≤ 2^k) : ordered v (merge v k xs ys) := by
  induction k generalizing xs ys with
  | zero =>
    apply layer_order hx hy
    intro t
    have hc : below v t xs ≤ xs.length := List.length_filter_le _ _
    have hd : below v t ys ≤ ys.length := List.length_filter_le _ _
    rw [pow_zero] at a b
    omega
  | succ k ih =>
    obtain ⟨hl,hr⟩ := split_order hx
    obtain ⟨hu,hv⟩ := split_order hy
    obtain ⟨h₁,h₂⟩ := split_half a
    obtain ⟨h₃,h₄⟩ := split_half b
    rw [merge]
    exact interleave_order (ih hl hu h₁ h₃) (ih hr hv h₂ h₄)
      (merge_counts hx hy (merge_perm _ _ _ _) (merge_perm _ _ _ _))

theorem sort_order (v : α → ℚ) (a : xs.length ≤ 2^k) : ordered v (sort v k xs) := by
  induction k generalizing xs with
  | zero =>
    rw [pow_zero] at a
    simp only [sort,ordered,List.pairwise_iff_getElem]
    intro i j _ _ _
    omega
  | succ k ih =>
    obtain ⟨hl,hr⟩ := split_half a
    rw [sort]
    exact merge_order (ih hl) (ih hr)
      ((sort_perm _ _ _).length_eq.trans_le hl) ((sort_perm _ _ _).length_eq.trans_le hr)

end DSA.RAM.Network
