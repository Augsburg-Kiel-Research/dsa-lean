/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMLayer

@[expose] public section

/-!
# Interleave sorted even and odd streams and correct adjacent inversions
-/
namespace DSA.RAM.Network
variable {α : Type} (v : α → ℚ)

def interleave : List α → List α → List α
  | [],ys => ys
  | x::xs,ys => x::layer v xs ys

theorem interleave_perm (xs ys : List α) : (interleave v xs ys).Perm (xs ++ ys) := by
  cases xs with
  | nil => exact List.Perm.refl _
  | cons x xs => exact (layer_perm v xs ys).cons _

variable {v} {xs ys : List α}

theorem interleave_order (hx : ordered v xs) (hy : ordered v ys)
    (h : ∀ t, below v t ys ≤ below v t xs ∧ below v t xs ≤ below v t ys+2) :
    ordered v (interleave v xs ys) := by
  cases xs with
  | nil => exact hy
  | cons x xs =>
    obtain ⟨hl,hr⟩ := cons_order.mp hx
    refine cons_order.mpr ⟨?_,layer_order hr hy ?_⟩
    · intro i hi
      rcases List.mem_append.mp ((layer_perm _ _ _).mem_iff.mp hi) with hi|hi
      · exact hl i hi
      · by_contra! hlt
        have hp := positive_below hi hlt
        have hn := none_below (v := v) (t := v x) (xs := x::xs) (by simpa using hl)
        exact hp.not_ge ((h (v x)).1.trans_eq hn)
    · intro t
      have hh := h t
      rw [count_cons] at hh
      split at hh
      · omega
      · rename_i hn
        have he : below v t xs = 0 := none_below (fun i hi =>
          (not_lt.mp hn).trans (hl i hi))
        omega

theorem merge_counts (hx : ordered v xs) (hy : ordered v ys)
    {a b : List α} (ha : a.Perm ((split xs).1 ++ (split ys).1))
    (hb : b.Perm ((split xs).2 ++ (split ys).2)) (t : ℚ) :
    below v t b ≤ below v t a ∧ below v t a ≤ below v t b + 2 := by
  rw [count_perm t ha,count_perm t hb,count_append,count_append]
  have := split_count hx t
  have := split_count hy t
  omega

end DSA.RAM.Network
