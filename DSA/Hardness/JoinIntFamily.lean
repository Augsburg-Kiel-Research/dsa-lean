/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.JoinIntSplice
public import DSA.Hardness.JoinLoss
public import DSA.Hardness.TwoQueueRole
public import DSA.Hardness.SplitTestColor

@[expose] public section

/-!
# Integer loss for the scale-two family

Interval coloring places the unit pieces into the fourteen-cell rooms.
Each of the four roles uses at most two labels. The lower label needs
two additions, the upper one three. This gives twenty operations in all.
-/

namespace DSA.Hardness.Joining
open Join Finset

namespace Family

variable {m q ℓ L z : ℕ} (p : Family m ℓ L z) {v W : Fin 3 → Fin m → Fin q}

theorem split_unit_opt (hw : Lists v W) :
    opt ((front ℓ z).P.splice ((suffix v W L p.pos).tape.splitAt 4)).input ≤ K m := by
  let C := suffix v W L p.pos
  have peak : C.tape.input.peak ≤ ((m*(7*2) : ℕ) : ℚ) :=
    (Two.program_peak hw L p.pos (by decide : 3 ≤ 3)).le
  have short (i : C.Job) : C.tape.height i ≤ 4 :=
    (Two.compile_bounds _ q 3 p.pos (by decide) i).2
  obtain ⟨layout⟩ := C.tape.split_layout (by decide : 0 < 7*2) short peak
  obtain ⟨y,fit⟩ := Prefix.embed (by decide : 0 < 2) p.width layout
  rw [p.peak]
  exact opt_le ⟨_,fit⟩

include p in
theorem integer_join (hq : q ≤ m) (hw : Lists v W)
    (bad : ∀ M : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑M) → M.card + m/4 ≤ q) :
    ∃ r, 2 ≤ r ∧ r ≤ 4 ∧ UnitGain r (K m) ((K m : ℝ)/(20*14280*L)) := by
  let C := suffix v W L p.pos
  have bounds (i : C.Job) : 3 ≤ C.tape.height i ∧ C.tape.height i ≤ 3+1 :=
    Two.compile_bounds _ q 3 p.pos (by decide) i
  have hc : Queue.Compatible C.tape.input (C.queueTag 3) :=
    Two.queues _ q 3 p.pos (by decide)
  have hk : 0 < K m := by unfold K; have := p.size; omega
  have number := units_20 (front ℓ z).P C.tape (C.queueTag 3)
    (fun i => C.queue_height i (bounds i))
  have loss := p.unsplit_gap hq hw bad (opt_feasible _)
  simpa only [Nat.cast_ofNat] using integer_join_of_count (front ℓ z).P C.tape (C.queueTag 3)
    hc (fun i => (bounds i).2) hk p.standard.pos (p.unsplit_peak hw)
    (by decide : 0 < 20) number (p.split_unit_opt hw) loss

end Family

theorem UnitGain.weaken {r N : ℕ} {a b : ℝ} (h : UnitGain r N a) (le : b ≤ a) :
    UnitGain r N b := by
  obtain ⟨I,J,fI,fJ,X,Y,f,P,op,integ,hx,hy,gain⟩ := h
  exact ⟨I,J,fI,fJ,X,Y,f,P,op,integ,hx,hy,(add_le_add le_rfl le).trans gain⟩

theorem Family.integer_log {m q ℓ L z : ℕ} (p : Family m ℓ L z)
    {v W : Fin 3 → Fin m → Fin q} (hq : q ≤ m) (hw : Lists v W)
    (bad : ∀ M : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑M) → M.card + m/4 ≤ q) :
    ∃ r, 2 ≤ r ∧ r ≤ 4 ∧ UnitGain r (K m) ((K m : ℝ)/(285600*Nat.clog 2 (K m))) := by
  obtain ⟨r,lo,hi,h⟩ := p.integer_join hq hw bad
  refine ⟨r,lo,hi,h.weaken ?_⟩
  have le : L ≤ Nat.clog 2 (K m) := by
    rw [p.bits]
    apply Nat.clog_mono_right
    unfold K
    have := p.size
    omega
  have := p.standard.pos
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
  norm_num
  exact_mod_cast le

/-- Some one value of r witnesses the loss at unbounded peaks. -/
theorem fixed_unit (gain : ℕ → ℝ)
    (many : ∀ n : ℕ, ∃ N ≥ n, ∃ r, 2 ≤ r ∧ r ≤ 4 ∧ UnitGain r N (gain N)) :
    ∃ r, 2 ≤ r ∧ r ≤ 4 ∧ ∀ n : ℕ, ∃ N ≥ n, UnitGain r N (gain N) := by
  by_contra! h
  obtain ⟨a,ha⟩ := h 2 le_rfl (by decide)
  obtain ⟨b,hb⟩ := h 3 (by decide) (by decide)
  obtain ⟨c,hc⟩ := h 4 (by decide) le_rfl
  obtain ⟨N,hN,r,lo,hi,w⟩ := many (max a (max b c))
  rcases (show r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl | rfl | rfl
  · exact ha N (by omega) w
  · exact hb N (by omega) w
  · exact hc N (by omega) w

end DSA.Hardness.Joining
