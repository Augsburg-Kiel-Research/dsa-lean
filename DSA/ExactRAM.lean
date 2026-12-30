/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ExactRAMCost
public import DSA.ExactRAMSpace

@[expose] public section

namespace DSA.RAM.Exact

/-! Theorem 3, Step 3. The processor receives the chronological
event list and an integer upper bound K on peak. Taking the actual
peak gives the bound in the manuscript. Memory includes address
bits for the predecessor table. The output follows original job IDs. -/

variable {K n : ℕ} {e : Events n} {h : Fin n → ℕ} {X : Instance (Fin n)}

def input (e : Events n) (h : Fin n → ℕ) (K : ℕ) :=
  encodeInput ((e.source h K).data n)

theorem input_size (e : Events n) (h : Fin n → ℕ) (K : ℕ) :
    (input e h K).size = 2*n*3+3 := by
  simp [input,encodeInput,Stream.data_length,Events.source]

def Solves (p : Program) (e : Events n) (h : Fin n → ℕ) (K : ℕ)
    (X : Instance (Fin n)) (t : ℕ) : Prop :=
  let I := input e h K
  let s := runFor p I t
  s.status = .halted ∧ s.time ≤ t ∧
  (∀ i ≤ t, footprint (runFor p I i) ≤ t) ∧
  ∃ (y : Fin n → ℕ) (C : ℕ), result s = output y ∧
    X.Optimal (fun i => (y i:ℝ)) C

theorem solved {p : Program} {t : ℕ} (hh : Solves p e h K X t) {u : ℕ} (hu : t ≤ u) :
    Solves p e h K X u := by
  obtain ⟨hs,ht,_,hy⟩ := hh
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hu
  have he : runFor p (input e h K) (t+d) = runFor p (input e h K) t := by
    rw [runFor,run_add]
    exact run_absorbed _ _ (by change (runFor p _ _).status ≠ _;simp [hs]) _
  unfold Solves
  dsimp only
  rw [he]
  refine ⟨hs,ht.trans hu,?_,hy⟩
  intro i hi
  exact (prefix_space _ _ hi).trans (by rw [he];exact ht.trans hu)

theorem exact (u : e.Sorted X) (hi : X.Integral h) (hk : X.peak ≤ K) :
    Solves program e h K X (time K n) := by
  let S := e.source h K
  have hh : S.N = 2*n := rfl
  have hs : S.Short (budget S.rows n) := Events.small hi hk (enough _ _)
  obtain ⟨ha,hb,hc⟩ := run (u.layout hi hk) hs
  apply solved (t := fuel S n) _ (fuel_le hh)
  exact ⟨ha,hb,fun i hi => (prefix_space _ _ hi).trans hb,hc⟩

end DSA.RAM.Exact

namespace DSA.RAM
open Exact

/-- A fixed binary RAM program with bit cost
c · 2^(14(K+1)(size(K)+1)) · (n+1) · (size(n)+1)^3. -/
theorem exact_integer_ram {n K : ℕ} {X : Instance (Fin n)} {h : Fin n → ℕ}
    {e : Events n} (u : e.Sorted X) (hi : X.Integral h) (hk : X.peak ≤ K) :
    Exact.Solves Exact.program e h K X (Exact.time K n) :=
  Exact.exact u hi hk

end DSA.RAM
