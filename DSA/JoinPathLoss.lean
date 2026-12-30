/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinTree

@[expose] public section

/-!
# Counting losses on a path

For each block of s depths, at most B of its 2^(s-1) endpoints
can survive in the starting component in any one row. Average over
the endpoints and extend the current path by one block incurring at
least m/2 removals. Each block uses a fresh set of depths.
-/

namespace DSA.Join.Binary
open Finset
open scoped Classical

abbrev Node (h : ℕ) := ↥(trees (h+1))
abbrev Job (h m : ℕ) := Node h × Fin m
abbrev Removal (m : ℕ) := Word → Fin m → Prop

variable {h m n s B : ℕ} {u : Word} {del : Removal m}

def survives (h : ℕ) (del : Removal m) (r : Fin m) (w : Word) :=
  w.length ≤ h ∧ ¬ del w r

def Small (h B : ℕ) (del : Removal m) :=
  ∀ r, Limited h B (survives h del r)

noncomputable def ends (h : ℕ) (del : Removal m) (u : Word) (n : ℕ) (r : Fin m) :=
  (words n).filter fun v => Reach (survives h del r) u (u++v)

noncomputable def failed (h : ℕ) (del : Removal m) (u v : Word) :=
  univ.filter fun r => ¬ Reach (survives h del r) u (u++v)

noncomputable def removed (h : ℕ) (del : Removal m) (a : ℕ) (u : Word) :=
  univ.filter fun i : Job h m => a ≤ i.1.val.length ∧ i.1.val <+: u ∧ del i.1.val i.2

theorem ends_bound (hl : Small h B del) (hu : u.length+n ≤ h) (r : Fin m) :
    (ends h del u n r).card ≤ B := by
  have hm : ∀ v ∈ ends h del u n r, u++v ∈ component h (survives h del r) u := by
    intro v hv
    obtain ⟨hm,hr⟩ := mem_filter.mp hv
    have := mem_words.mp hm
    exact mem_filter.mpr ⟨mem_trees.mpr (by rw [List.length_append]; omega),hr⟩
  exact (card_le_card_of_injOn (u ++ ·) hm (by intro i _ j _ he; simpa using he)).trans (hl r u)

theorem many_fail (hl : Small h B del) (hu : u.length+n ≤ h) (hb : 2*B ≤ 2^n) :
    ∃ v ∈ words n, m ≤ 2*(failed h del u v).card := by
  let f (v : Word) (r : Fin m) := if Reach (survives h del r) u (u++v) then 1 else 0
  have hs : (∑ v ∈ words n, ∑ r, f v r) ≤ m*B := by
    rw [sum_comm]
    have he (r : Fin m) : (∑ v ∈ words n, f v r) ≤ B := by
      simpa [f,← sum_filter,ends] using ends_bound hl hu r
    simpa using sum_le_card_nsmul univ (fun r => ∑ v ∈ words n, f v r) B (fun r _ => he r)
  by_contra! hf
  have he (v : Word) (hv : v ∈ words n) : m < 2*(∑ r, f v r) := by
    have hh := hf v hv
    have hx : (∑ r, f v r) + (failed h del u v).card = m := by
      have hy := card_filter_add_card_filter_not (s := univ)
        (fun r => Reach (survives h del r) u (u++v))
      simpa [failed,f,← sum_filter] using hy
    omega
  have hn : (words n).Nonempty := card_pos.mp (by rw [words_count]; exact Nat.pow_pos (by decide))
  have hi := sum_lt_sum_of_nonempty hn he
  rw [← mul_sum,sum_const,smul_eq_mul,words_count] at hi
  have hh := Nat.mul_le_mul_right m hb
  rw [mul_assoc,mul_comm B] at hh
  omega

theorem removed_card (v : Word) (hu : (u++v).length ≤ h) :
    (failed h del u v).card ≤ (removed h del u.length (u++v)).card := by
  have he (r : Fin m) (hr : r ∈ failed h del u v) :
      ∃ i ∈ removed h del u.length (u++v), i.2 = r := by
    by_contra hn
    apply (mem_filter.mp hr).2
    apply whole
    intro w hl hw
    have hh := hw.length_le.trans hu
    refine ⟨hh,fun hd => ?_⟩
    exact hn ⟨(⟨w,mem_trees.mpr (by omega)⟩,r),
      mem_filter.mpr ⟨mem_univ _,hl.length_le,hw,hd⟩,rfl⟩
  have hs : failed h del u v ⊆ (removed h del u.length (u++v)).image Prod.snd :=
    fun r hr => mem_image.mpr (he r hr)
  exact (card_le_card hs).trans card_image_le

theorem extend_path (hl : Small h B del) (hu : u.length + s ≤ h)
    (hs : 1 ≤ s) (hb : 2*B ≤ 2^(s-1)) :
    ∃ w, w.length = u.length+s ∧ u <+: w ∧
        m ≤ 2*(removed h del (u.length+1) w).card := by
  let a := u ++ [false]
  have ha : a.length = u.length+1 := by simp [a]
  obtain ⟨v,hv,hf⟩ := many_fail hl (u := a) (by omega) hb
  have hn := mem_words.mp hv
  have hh : (a++v).length = u.length+s := by rw [List.length_append]; omega
  exact ⟨a++v,hh,(List.prefix_append _ [false]).trans (List.prefix_append a v),
    by rw [← ha]; exact hf.trans (Nat.mul_le_mul_left _ (removed_card _ (hh.le.trans hu)))⟩

theorem extend_cost (del : Removal m) {u v : Word} (hp : u <+: v) :
    (removed h del 0 u).card + (removed h del (u.length+1) v).card ≤
    (removed h del 0 v).card := by
  have hd : Disjoint (removed h del 0 u) (removed h del (u.length+1) v) := by
    apply disjoint_left.mpr
    intro i hi hj
    exact (mem_filter.mp hj).2.1.not_gt (Nat.lt_succ_of_le (mem_filter.mp hi).2.2.1.length_le)
  rw [← card_union_of_disjoint hd]
  apply card_le_card
  intro i hi
  rw [removed,mem_filter]
  rcases mem_union.mp hi with hi|hi
  · obtain ⟨_,_,hh,hg⟩ := mem_filter.mp hi
    exact ⟨mem_univ _,Nat.zero_le _,hh.trans hp,hg⟩
  · obtain ⟨_,_,hh,hg⟩ := mem_filter.mp hi
    exact ⟨mem_univ _,Nat.zero_le _,hh,hg⟩

theorem path (hl : Small h B del) (hs : 1 ≤ s) (hb : 2*B ≤ 2^(s-1))
    (hn : n*s ≤ h) : ∃ w : Word, w.length = n*s ∧ n*m ≤ 2*(removed h del 0 w).card := by
  induction n with
  | zero => exact ⟨[],by simp,by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul] at hn
    obtain ⟨u,hu,hh⟩ := ih (by omega)
    obtain ⟨v,hv,hp,hf⟩ := extend_path hl (u := u) (by omega) hs hb
    have he := extend_cost (h := h) del hp
    exact ⟨v,by rw [hv,hu,Nat.succ_mul],by rw [Nat.succ_mul]; omega⟩

end DSA.Join.Binary
