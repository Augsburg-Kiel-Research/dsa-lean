/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxPay

@[expose] public section

/-!
# Destination assignments throughout the recursion

A local assignment records one vector per open box. New vectors do not
depend on the query time. At each slot the inherited assignments agree
with the local ones in every box that was already open.
-/

namespace DSA.Box.Auxiliary

open Finset Availability

variable {ι δ : Type} [Fintype δ] [DecidableEq δ] (X : Instance ι)
    (L : δ → ℚ → Prop) (a : ι → δ → ℚ) (o : δ) (τ : ℚ)

def debit (k : ℕ) (W : ℕ → δ → ℚ) (d : δ) := ∑ j ∈ range k, W j d

structure Settled (D : ℚ → Prop) (A : Finset ι) (k : ℕ) (W : ℕ → δ → ℚ) : Prop where
  paid : Paid X L a o τ D A k (debit k W)
  pos : ∀ j < k, ∀ d, 0 ≤ W j d
  total : ∀ j < k, ∑ d, W j d = τ^18
  allowed : ∀ j < k, ∀ d, W j d ≠ 0 → ∀ t, D t → L d t

variable {X L a o τ} {D E : ℚ → Prop} {A S : Finset ι} {k n : ℕ}
    {W : ℕ → δ → ℚ}

theorem Settled.restrict (ha : Allocation X L a) (h : Settled X L a o τ D A k W)
    (hd : ∀ t, E t → D t) (hs : A ⊆ S) : Settled X L a o τ E S k W :=
  ⟨h.paid.restrict ha hd hs,h.pos,h.total,
    fun j hj d he t ht => h.allowed j hj d he t (hd t ht)⟩

theorem Settled.grow (ha : Allocation X L a) (ho : ∀ t, L o t) (ht : 0 < τ)
    (h : Settled X L a o τ D A k W) (hn : k ≤ n)
    (hp : k < n → (n : ℚ)*τ^18 ≤ (∑ i ∈ persistent X D A, X.height i) + 3*τ) :
    ∃ V, Settled X L a o τ D A n V ∧ ∀ j < k, V j = W j := by
  rcases hn.eq_or_lt with he | hlt
  · subst n
    exact ⟨W,h,fun _ _ => rfl⟩
  obtain ⟨b,hb,hb',ha',hp'⟩ := h.paid.opening ha ho ht hlt (hp hlt)
  let V := fun j => if j < k then W j else b
  have he : debit n V = fun d => debit k W d + ((n-k : ℕ):ℚ)*b d := by
    funext d
    unfold debit
    let T := range n \ range k
    have hc : T.card = n-k := by
      unfold T
      rw [card_sdiff_of_subset (range_mono hn),card_range,card_range]
    have h₁ : ∑ j ∈ range k, V j d = ∑ j ∈ range k, W j d := by
      apply sum_congr rfl
      intro j hj
      rw [show V j = W j from ite_eq_left (mem_range.mp hj)]
    have h₂ : ∑ j ∈ T, V j d = T.card • b d := by
      rw [← sum_const]
      apply sum_congr rfl
      intro j hj
      have h' : ¬ j < k := fun he => (mem_sdiff.mp hj).2 (mem_range.mpr he)
      rw [show V j = b from ite_eq_right h']
    rw [nsmul_eq_mul,hc] at h₂
    rw [← sum_sdiff (range_mono hn), h₁, h₂,add_comm]
  refine ⟨V,⟨by rw [he]; exact hp',?_,?_,?_⟩,fun j hj => ite_eq_left hj⟩
  · intro j _ d
    unfold V
    split
    · exact h.pos _ (by assumption) _
    · exact hb _
  · intro j _
    by_cases hj : j < k
    · rw [show V j = W j from ite_eq_left hj]
      exact h.total _ hj
    · rw [show V j = b from ite_eq_right hj]
      exact hb'
  · intro j _ d
    unfold V
    split
    · exact h.allowed _ (by assumption) _
    · exact ha' _

theorem settled_root (X : Instance ι) (L : δ → ℚ → Prop) (a : ι → δ → ℚ) (o : δ)
    (ht : 0 < τ) (D : ℚ → Prop) : Settled X L a o τ D ∅ 0 (fun _ _ => 0) := by
  have h : debit 0 (fun _ _ => 0) = (fun _ : δ => 0) := by funext d; simp [debit]
  exact ⟨by rw [h]; exact paid_root X L a o ht D, by simp, by simp, by simp⟩

end DSA.Box.Auxiliary
