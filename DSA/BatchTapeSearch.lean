/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchTapeGrid

@[expose] public section

namespace DSA.Batch.Code
open Machine

/-! The search first filters capacities by nonempty answer and then
replays the least accepted capacity. Testing all capacities up to the
single-exponential padding changes only the constant in its exponent. -/

def accepted (g : ℚ) (rs : List Row) (pad : ℕ) :=
  (List.range (pad+1)).filter fun C => !(one g rs pad C).isEmpty

def sweep (g : ℚ) (rs : List Row) (pad : ℕ) : Answer :=
  let c := (accepted g rs pad).headD 0
  (c,(one g rs pad c).headD [])

variable {n C pad K : ℕ} (X : Instance (Fin n)) {g : ℚ}

theorem sweep_le (hg : 0 < g) (hk : ∀ t, (X.live t).card ≤ K)
    (hp : (C+1)^K ≤ pad) (hc : C ≤ pad) {x : Fin n → ℕ}
    (hx : X.Fits (fun i => (slot g (x i) : ℝ)) (slot g C)) :
    let w := sweep g (rows X) pad
    X.Fits (fun i => (read g w i.val : ℝ)) (height g w) ∧ height g w ≤ slot g C := by
  let L := accepted g (rows X) pad
  have hh : C ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le hc),
    by simpa only [Bool.not_eq_true'] using ((one_iff X hg hk hp).mpr ⟨_,hx⟩)⟩
  have hs : L.Pairwise (· ≤ ·) := List.pairwise_le_range.filter _
  have hu : L.headD 0 ∈ L ∧ L.headD 0 ≤ C := by
    generalize L = l at hh hs ⊢
    cases l with
    | nil => contradiction
    | cons i l =>
      refine ⟨List.mem_cons_self ..,?_⟩
      rcases List.mem_cons.mp hh with h|h
      · exact le_of_eq h.symm
      exact (List.pairwise_cons.mp hs).1 _ h
  have hn := (List.mem_filter.mp hu.1).2
  simp only [Bool.not_eq_true'] at hn
  have ht : (one g (rows X) pad (L.headD 0)).head? =
      some ((one g (rows X) pad (L.headD 0)).headD []) := by
    generalize one g (rows X) pad (L.headD 0) = l at hn ⊢
    cases l <;> simp at hn ⊢
  exact ⟨one_sound X hg hk ((Nat.pow_le_pow_left (Nat.succ_le_succ hu.2) K).trans hp) ht,
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu.2) hg.le⟩

theorem credit {d c k : ℕ} (hd : 0 < d) (hk : k ≤ 256*d^2) (hc : c ≤ k^2) :
    (c+1)^(128*d) ≤ budget d ∧ c ≤ budget d := by
  have hp := trial_bound (m := 1) hd hk
  rw [one_mul,mul_one] at hp
  have ht := Nat.succ_le_succ hc
  exact ⟨(Nat.pow_le_pow_left ht _).trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hp),
    hc.trans ((Nat.le_succ _).trans
      ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))).trans hp))⟩

theorem scaled (p : Params) (hm : ∀ i, p.u ≤ X.height i) (h : X.peak ≤ 2) :
    let w := sweep p.g (rows X) (budget p.D)
    X.Fits (fun i => (read p.g w i.val : ℝ)) (height p.g w) ∧
      ∀ T, X.Feasible T → (height p.g w : ℝ) ≤ (1+p.a)*T := by
  let Z := grid X p.g p.gp
  have hi := integral X p.gp
  have hl := live_limit X p.u p.up hm h p.live
  have hu (i) := mul_le_mul_of_nonneg_left (hm i) p.pos.le
  have hk := grid_limit X p.gp p.a p.pos hu h p.height
  obtain ⟨C,x,_,hx,ho⟩ := hi.search (List.nodup_finRange n) (fun _ => List.mem_finRange _)
  have hc : C ≤ ⌈Z.peak⌉₊ ^ 2 := by
    exact_mod_cast ho _ (Z.feasible_square hi.unit (Nat.le_ceil _))
  obtain ⟨hp,hc'⟩ := credit p.dp hk hc
  have hf : X.Fits (fun i => (slot p.g (x i) : ℝ)) (slot p.g C) := by
    have hh := (back X p.gp).restore (H := C) (y := fun i => x i) (by simpa using hx)
    simpa [Sweep.expand,slot] using hh
  obtain ⟨hs,he⟩ := sweep_le X p.gp hl hp hc' hf
  refine ⟨hs,?_⟩
  rintro T ⟨y,hy⟩
  apply (Rat.cast_le.mpr he).trans
  have hg : (0 : ℝ) < p.g := by exact_mod_cast p.gp
  have hb := ho _ ⟨_,hy.dilate (c := (1+(p.a:ℝ))/p.g) (Y := Z)
    (by exact_mod_cast (show 0 ≤ (1+p.a)/p.g from
      div_nonneg (add_nonneg zero_le_one p.pos.le) p.gp.le))
    (fun _ _ h => h) (fun i => by exact_mod_cast increase X p.gp p.a p.pos hu i)⟩
  rw [slot,Rat.cast_mul,Rat.cast_natCast]
  apply (mul_le_mul_of_nonneg_left hb hg.le).trans
  rw [← mul_assoc,mul_div_cancel₀ _ hg.ne']

end DSA.Batch.Code
