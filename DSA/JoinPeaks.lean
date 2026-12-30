/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinBlocks

@[expose] public section

/-!
# Peak and total weight of the multiscale array

Every active request of one scale belongs to the same block.
Each block contains m² requests and has weight d m². Thus the
peak is at most (h+1)m² while the total weight is (h+1)m³/4.
-/

namespace DSA.Join.Phases
open Finset
open scoped Classical

namespace Schedule
variable {α : Type} [Fintype α] {m R : ℕ} (T : Schedule α m R)

def peak := univ.sup (fun i => (T.live (T.start i)).card)

theorem load (s : ℕ) : T.instanceOf.load s = ((T.live s).card : ℚ) := by
  have he : T.instanceOf.live s = T.live s := by
    ext i
    rw [Instance.mem_live,Instance.Active,mem_live]
    simp [instanceOf]
  rw [Instance.load,he]
  simp [instanceOf]

theorem peak_eq : T.instanceOf.peak = (T.peak : ℚ) := by
  apply le_antisymm
  · rw [Instance.peak]
    apply max'_le
    intro x hx
    rcases mem_insert.mp hx with rfl|hs
    · exact Nat.cast_nonneg _
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
      change T.instanceOf.load (T.start i : ℚ) ≤ _
      rw [T.load]
      exact Nat.cast_le.mpr (le_sup (f := fun i => (T.live (T.start i)).card) hi)
  · have hh : ∃ k : ℕ, T.instanceOf.peak = k ∧ k ≤ T.peak := by
      have hx := max'_mem _ (insert_nonempty (0:ℚ) (univ.image
        (fun i => T.instanceOf.load (T.instanceOf.start i))))
      change T.instanceOf.peak ∈ _ at hx
      rcases mem_insert.mp hx with he|hs
      · exact ⟨0,by simp [he],Nat.zero_le _⟩
      · obtain ⟨i,hi,he⟩ := mem_image.mp hs
        exact ⟨_,he.symm.trans (T.load (T.start i)),le_sup
          (f := fun i => (T.live (T.start i)).card) hi⟩
    obtain ⟨k,hk,_⟩ := hh
    rw [hk,Nat.cast_le]
    apply Finset.sup_le
    intro i _
    apply (Nat.cast_le (α := ℚ)).mp
    rw [← hk,← T.load]
    exact T.instanceOf.load_le_peak _

theorem live_le (s : ℕ) : (T.live s).card ≤ T.peak := by
  rw [← Nat.cast_le (α := ℚ),← T.peak_eq,← T.load]
  exact T.instanceOf.load_le_peak _

end Schedule

namespace Blocks
variable {h : ℕ}

theorem digits (k : Scale h) : Fintype.card (Digit k) = size h := by
  simp [Digit,Fintype.card_prod,size_eq]

theorem weight (h : ℕ) :
    4 * (∑ i, (table h).w i) = (h+1)*size h^3 := by
  rw [Fintype.sum_sigma,mul_sum]
  have he (k : Scale h) : 4 * (∑ i : Family k, (table h).w ⟨k,i⟩) = size h^3 := by
    change 4*(∑ _ : Family k, d k) = _
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_prod,digits,Fintype.card_fin]
    calc
      _ = (4*d k*q k)*size h^2 := by ring
      _ = _ := by rw [block_eq]; ring
  simp [he]

theorem earlier_block {k : Scale h} (u v : Family k) (hl : u.1 < v.1) :
    (table h).stop ⟨k,u⟩ ≤ (table h).start ⟨k,v⟩ := by
  have hh := Nat.mul_le_mul_left (4*d k) (show u.1.val + 1 ≤ v.1.val from hl)
  rw [Nat.mul_succ] at hh
  have hu := last_bounds (Sigma.mk k u)
  have hv := first_bounds (Sigma.mk k v)
  apply le_trans ((table h).stop_le ⟨k,u⟩)
  apply le_trans _ ((table h).start_gt ⟨k,v⟩).le
  apply Nat.mul_le_mul_right
  change 2*last ⟨k,u⟩+1 ≤ 2*first ⟨k,v⟩+1
  simp only [base] at hu hv
  omega

theorem live_upper (h s : ℕ) : ((table h).live s).card ≤ (h+1)*size h^2 := by
  let A := (table h).live s
  let f : Job h → (Σ k : Scale h, Digit k × Digit k) := fun i => ⟨i.1,i.2.2⟩
  have hi : Set.InjOn f (A : Set (Job h)) := by
    rintro ⟨k,u⟩ hu ⟨l,v⟩ hv he
    change (Sigma.mk k u.2 : Σ k : Scale h, Digit k × Digit k) = Sigma.mk l v.2 at he
    obtain ⟨rfl,hv'⟩ := Sigma.mk.inj he
    have hu' := (table h).mem_live.mp hu
    have hw := (table h).mem_live.mp hv
    have heq : u.1 = v.1 := by
      rcases lt_trichotomy u.1 v.1 with hl|hl|hl
      · exact False.elim (hu'.2.not_ge ((earlier_block u v hl).trans hw.1))
      · exact hl
      · exact False.elim (hw.2.not_ge ((earlier_block v u hl).trans hu'.1))
    rw [show u = v from Prod.ext heq (eq_of_heq hv')]
  have hm := card_le_card_of_injOn f (fun i _ => mem_univ _) hi
  rw [card_univ,Fintype.card_sigma] at hm
  simpa [Fintype.card_prod,size_eq,sq] using hm

theorem peak_bounds (h : ℕ) :
    size h^2 ≤ (table h).peak ∧ (table h).peak ≤ (h+1)*size h^2 := by
  constructor
  · let k : Scale h := ⟨0,by omega⟩
    let a : Fin (q k) := ⟨0,q_pos _⟩
    let f : Digit k × Digit k → Job h := fun u => ⟨k,a,u⟩
    have hh : ∀ u ∈ univ, f u ∈ (table h).live (2*size h) := by
      intro u _
      rw [Schedule.endpoint]
      have h₁ := first_bounds (f u)
      have h₂ := last_bounds (f u)
      change 2*first (f u)+1 < 2 ∧ 2 ≤ 2*last (f u)
      have he : base (f u) = 0 := by simp [base,f,a]
      have hd : d (f u).1 = 1 := rfl
      omega
    have hb := card_le_card_of_injOn f hh (by
      intro x _ y _ hxy
      simpa [f] using hxy)
    apply le_trans _ ((table h).live_le (2*size h))
    simpa [Fintype.card_prod,size_eq,sq] using hb
  · exact Finset.sup_le (fun i _ => live_upper _ _)

end Blocks
end DSA.Join.Phases
