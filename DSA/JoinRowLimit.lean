/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinTreePacking
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Lower bound for deleting lifetime groups in fixed rows

Choose floor(h/s) successive blocks after the root. The final path
can be charged at a common slot of its last two vertices, since every
earlier ancestor strictly contains the final interval.
-/

namespace DSA.Join.Binary
open Finset
open scoped Classical

variable {h m s B : ℕ} {del : Removal m}

def block (B : ℕ) := Nat.clog 2 (4*B)

theorem block_pos (hb : 1 ≤ B) : 1 ≤ block B := Nat.clog_pos (by decide) (by omega)

theorem block_size (hb : 1 ≤ B) : 2*B ≤ 2^(block B-1) := by
  have hh : 4*B ≤ 2^block B := Nat.le_pow_clog (by decide) _
  have := block_pos hb
  have he : 2^(block B-1)*2 = 2^block B := by rw [← pow_succ,Nat.sub_add_cancel this]
  omega

noncomputable def charged (h : ℕ) (del : Removal m) (t : ℚ) :=
  univ.filter (fun i : Job h m => (span i.1.val).active t ∧ del i.1.val i.2)

noncomputable def loss (h : ℕ) (hm : 1 ≤ m) (del : Removal m) (t : ℚ) :=
  ∑ i ∈ charged h del t, (instanceOf h hm).height i

theorem loss_eq (h : ℕ) (hm : 1 ≤ m) (del : Removal m) (t : ℚ) :
    loss h hm del t = (charged h del t).card / (pieces h m : ℚ) := by
  simp [loss,instanceOf,nsmul_eq_mul,div_eq_mul_inv]

theorem path_charge (hl : Small h B del) (hb : 1 ≤ B) :
    ∃ t, (h/block B)*m ≤ 2*(charged h del t).card := by
  obtain ⟨v,_,hv⟩ := path hl (block_pos hb) (block_size hb) (Nat.div_mul_le_self h (block B))
  obtain ⟨t,ht⟩ := common_slot v
  refine ⟨t,hv.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro i hi
  obtain ⟨_,_,hh,hg⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_univ _,ht _ hh,hg⟩

theorem ratio (hs : 1 ≤ s) (hh : 2*s ≤ h) {C : ℕ} (hc : h/s*m ≤ 2*C) :
    pieces h m ≤ 12*s*C := by
  have hl := Nat.mod_add_div h s
  have hr := Nat.mod_lt h hs
  have hu : h ≤ 2*(s*(h/s)) := by omega
  calc
    _ ≤ m*(3*h) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ m*(3*(2*(s*(h/s)))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu)
    _ = (6*s)*(h/s*m) := by ring
    _ ≤ (6*s)*(2*C) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

theorem row_limit (hm : 1 ≤ m) (hb : 1 ≤ B) (hh : 2*block B ≤ h) (hl : Small h B del) :
    ∃ t, (1:ℚ)/(12*block B) ≤ loss h hm del t := by
  obtain ⟨t,ht⟩ := path_charge hl hb
  refine ⟨t,?_⟩
  rw [loss_eq,div_le_div_iff₀ (by exact_mod_cast (show 0 < 12*block B from
    Nat.mul_pos (by decide) (block_pos hb))) (by exact_mod_cast pieces_pos h hm),
    one_mul,mul_comm (↑(charged h del t).card : ℚ)]
  exact_mod_cast ratio (block_pos hb) hh ht

end DSA.Join.Binary
