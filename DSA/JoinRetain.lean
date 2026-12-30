/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinReserve

@[expose] public section

/-!
# Pulling a placement through the row selection

Map each joined pair to a reserved occurrence of the same lifetime and
each other request to itself. This preserves all time intersections.
Every reserved row doubles and every even block retains its length.
-/

namespace DSA.Join.Rows

variable {ι π τ : Type}
variable {Y : Instance (Together ι π τ)} {e z : Apart ι π τ → ℕ}
variable {r : π → Units π} {n m : ℕ}

def lifetime (Y : Instance (Together ι π τ)) (i : π) :=
  (Y.start (.inr (.inl i)),Y.stop (.inr (.inl i)))

def address (z : Apart ι π τ → ℕ) (u : Units π) := z (.inr (.inl u))

def pick (r : π → Units π) : Together ι π τ → Apart ι π τ :=
  Sum.map id (Sum.map r id)

theorem pick_injective (hr : Function.Injective r) :
    Function.Injective (@pick ι π τ r) := by
  rintro (i|i|i) (j|j|j) <;> simp [pick,hr.eq_iff]

theorem pick_meet (hg : ∀ i, lifetime Y (r i).1 = lifetime Y i)
    {i j : Together ι π τ} (h : Y.Meet i j) : (cut Y).Meet (pick r i) (pick r j) := by
  have he (k : Together ι π τ) :
      ((cut Y).start (pick r k), (cut Y).stop (pick r k)) = (Y.start k,Y.stop k) := by
    rcases k with k|k|k
    · rfl
    · exact hg k
    · rfl
  simp only [Prod.mk.injEq] at he
  rwa [Instance.Meet,(he i).1,(he j).1,(he i).2,(he j).2]

theorem Layout.distinct (h : Layout (cut Y) e z n)
    (i j : Units π) (hg : lifetime Y i.1 = lifetime Y j.1)
    (hz : address z i = address z j) : i = j := by
  by_contra hn
  have hm : (cut Y).Meet (.inr (.inl i)) (.inr (.inl j)) := by
    simp only [lifetime,Prod.mk.injEq] at hg
    change Y.Meet (.inr (.inl i.1)) (.inr (.inl j.1))
    rw [Instance.Meet,hg.1,hg.2]
    exact ⟨Y.valid _,Y.valid _⟩
  have he := h.sep _ _ (by simpa using hn) hm
  have hp := h.pos (.inr (.inl i))
  have hq := h.pos (.inr (.inl j))
  unfold address at hz
  omega

structure Rounded (Y : Instance (Together ι π τ)) (e : Apart ι π τ → ℕ) : Prop where
  left : ∀ i, (cut Y).height (.inl i) ≤ (e (.inl i) : ℚ) ∧ 2 ∣ e (.inl i)
  unit : ∀ i, e (.inr (.inl i)) = 1
  right : ∀ i, (cut Y).height (.inr (.inr i)) ≤ (e (.inr (.inr i)) : ℚ) ∧
    2 ∣ e (.inr (.inr i))

theorem even_image (b : ℕ → Bool) (x : ℕ) {h : ℚ} {k : ℕ} (hh : h ≤ (k : ℚ))
    (hk : 2 ∣ k) : (stretch b x : ℝ) + h ≤ stretch b (x+k) := by
  obtain ⟨t,rfl⟩ := hk
  have hh' : (h : ℝ) ≤ ((2*t : ℕ) : ℝ) := by exact_mod_cast hh
  exact (add_le_add_right hh' _).trans (by exact_mod_cast retained b x t)

theorem Rounded.image (he : Rounded Y e) (hy : ∀ i, Y.height (.inr (.inl i)) = 2)
    {b : ℕ → Bool} (hr : ∀ i, b (address z (r i)) = true)
    (i : Together ι π τ) : (stretch b (z (pick r i)) : ℝ) + Y.height i ≤
      stretch b (z (pick r i) + e (pick r i)) := by
  rcases i with i|i|i
  · exact even_image b _ (he.left i).1 (he.left i).2
  · rw [hy]
    change (stretch b (address z (r i)) : ℝ) + ((2:ℚ):ℝ) ≤
      stretch b (address z (r i) + e (.inr (.inl (r i))))
    rw [he.unit,← selected b (hr i)]
    simp
  · exact even_image b _ (he.right i).1 (he.right i).2

theorem alternating_even [Fintype π] (hy : ∀ i, Y.height (.inr (.inl i)) = 2)
    (he : Rounded Y e) (h : Layout (cut Y) e z n)
    (hg : Generated n (lifetime Y) (address z) m) : Y.Feasible ((n+m+1 : ℕ) : ℝ) := by
  have hz (u : Units π) : address z u < n := by
    have hu := h.top (.inr (.inl u))
    rwa [he.unit] at hu
  obtain ⟨b,hb,r,hi,hl,hr⟩ := hg.injection hz
  have step (i : Together ι π τ) (k : ℕ) (hk : z (pick r i)+e (pick r i) ≤ k) :
      (stretch b (z (pick r i)) : ℝ) + Y.height i ≤ stretch b k :=
    (he.image hy hr i).trans (Nat.cast_le.mpr (stretch_mono b hk))
  refine ⟨fun i => (stretch b (z (pick r i)) : ℝ),
    Nat.cast_nonneg _,fun i => Nat.cast_nonneg _,fun i => ?_,fun i j hn hm => ?_⟩
  · exact (step i n (h.top _)).trans (Nat.cast_le.mpr (stretch_bound b hb))
  · exact (h.sep _ _ ((pick_injective hi).ne hn) (pick_meet hl hm)).imp (step i _) (step j _)

end DSA.Join.Rows
