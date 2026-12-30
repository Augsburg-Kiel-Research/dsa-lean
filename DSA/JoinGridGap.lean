/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinGridLayout

@[expose] public section

/-!
# Every final triple contains a vacancy at some earlier time

Inspect the initial pair at the middle address of a final triple.
If the triple has no vacancy, both addresses of that pair must pass
directly to central cells and then directly to the triple. The two
cells would have the same row and column.
-/

namespace DSA.Join.Grid

variable {a b H : ℕ} {z : Job a b → ℕ}

def Holds (z : Job a b → ℕ) (i : Job a b) (q : ℕ) :=
  z i ≤ q ∧ q < z i + width i

def Used (z : Job a b → ℕ) (t q : ℕ) :=
  ∃ i, first i ≤ t ∧ t < last i ∧ Holds z i q

structure Placed (z : Job a b → ℕ) (H : ℕ) : Prop where
  top : ∀ i, z i + width i ≤ H
  unique : ∀ i j q, Holds z i q → Holds z j q →
    first i < last j → first j < last i → i = j

theorem floor {y : Job a b → ℝ} {C : ℝ} (hy : (joined a b).Fits y C) :
    Placed (fun i => ⌊y i⌋₊) ⌊C⌋₊ := by
  classical
  have he : (joined a b).Integral width := fun _ => rfl
  have hv := he.floor hy (Finset.univ.toList)
  refine ⟨fun i => hv.1 i (by simp),?_⟩
  intro i j q hi hj h₁ h₂
  by_contra hn
  have hh := hv.2 i (by simp) j (by simp) hn ((meet i j).mpr ⟨h₁,h₂⟩)
  unfold Holds at hi hj
  dsimp only at hi hj hh
  omega

namespace Placed
variable (h : Placed z H)
include h

theorem left {q : ℕ} {r : Pair a b} (hp : Holds z (.inr (.inl r)) q)
    (hu : Used z (r.1.val+1) q) :
    ∃ c : Cell a b, Holds z (.inl c) q ∧ c.1 = r.1 := by
  obtain ⟨i,hi,hj,hq⟩ := hu
  rcases i with c|p|u
  · have hn := fun hl hr => h.unique _ _ q hp hq hl hr
    have hlo : r.1.val ≤ c.1.val := le_of_not_gt fun hlt => by
      cases hn (by simp [first,last]) (by simp [first,last,hlt])
    simp only [first,last,Sum.elim_inl] at hi hj
    refine ⟨c,hq,Fin.ext ?_⟩
    omega
  · have he := h.unique _ _ q hp hq (by simp [first,last]) (by simp [first,last])
    simp only [Sum.inr.injEq,Sum.inl.injEq] at he
    subst p
    exact (lt_irrefl _ hj).elim
  · simp only [first,Sum.elim_inr] at hi
    omega

theorem right {q : ℕ} {u : Triple a b} (ht : Holds z (.inr (.inr u)) q)
    (hu : Used z (a+u.2.val) q) :
    ∃ c : Cell a b, Holds z (.inl c) q ∧ c.2 = u.2 := by
  obtain ⟨i,hi,hj,hq⟩ := hu
  rcases i with c|p|v
  · have hn := fun hl hr => h.unique _ _ q ht hq hl hr
    have hlo : c.2.val ≤ u.2.val := le_of_not_gt fun hlt => by
      cases hn (by simp [first,last,hlt]) (by simp [first,last]; omega)
    simp only [first,last,Sum.elim_inl] at hi hj
    refine ⟨c,hq,Fin.ext ?_⟩
    omega
  · simp only [last,Sum.elim_inr,Sum.elim_inl] at hj
    omega
  · have he := h.unique _ _ q ht hq (by simp [first,last]) (by simp [first,last])
    simp only [Sum.inr.injEq] at he
    subst v
    exact (Nat.not_succ_le_self _ hi).elim

theorem pass {q : ℕ} {r : Pair a b} {u : Triple a b}
    (hp : Holds z (.inr (.inl r)) q) (ht : Holds z (.inr (.inr u)) q)
    (hu : ∀ t, t < a+b → Used z t q) : q = z (.inl (r.1,u.2)) := by
  have hb := u.2.isLt
  obtain ⟨c,hc,h₁⟩ := h.left hp (hu _ (by omega))
  obtain ⟨d,hd,h₂⟩ := h.right ht (hu _ (by omega))
  have he := h.unique _ _ q hc hd (by simp [first,last]; omega) (by simp [first,last]; omega)
  simp only [Sum.inl.injEq] at he
  subst d
  rw [← h₁,← h₂,Prod.mk.eta]
  simp only [Holds,width,Sum.elim_inl] at hc
  omega

theorem vacancy (u : Triple a b) :
    ∃ t q, t < a+b ∧ Holds z (.inr (.inr u)) q ∧ ¬ Used z t q := by
  by_contra! hno
  let j : Job a b := .inr (.inr u)
  have hh : Holds z j (z j+1) := by
    change z j ≤ z j + 1 ∧ z j+1 < z j+3
    omega
  have hb := u.2.isLt
  obtain ⟨i,h₁,_,hm⟩ := hno 0 _ (by omega) hh
  rcases i with c|r|v
  · simp [first] at h₁
  · let i : Job a b := .inr (.inl r)
    have hl : z i ≤ z j+1 ∧ z j+1 < z i+2 := hm
    have both (q : ℕ) (hq : z i ≤ q) (hq' : q < z i+2) :
        q = z (.inl (r.1,u.2)) := by
      have ht : Holds z j q := by
        change z j ≤ q ∧ q < z j+3
        omega
      exact h.pass (r := r) ⟨hq,hq'⟩ ht (fun t h => hno t q h ht)
    have hb := both (z i) le_rfl (by omega)
    have hc := both (z i+1) (by omega) (by omega)
    omega
  · simp [first] at h₁

end Placed
end DSA.Join.Grid
