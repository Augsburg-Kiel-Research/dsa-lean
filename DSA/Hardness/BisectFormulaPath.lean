/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.BisectFormulaCode

@[expose] public section

/-!
## A placement for repeated copies of the three-height program

The cover routes the copies of each triple separately. Both triple
roles retain the same label. The two coordinate roles use the same
destination except between the two class changes. Every comparison
uses the original bits, including the tests of rank bits.
-/

namespace DSA.Hardness.Tests.Copies
open DSA.Hardness.Tests.Frame

variable {m q U k r Q : ℕ} {v W : Fin 3 → Fin m → Fin q}
  (p : Plan v W k) (e : Fin r ≃ Fin m × Fin k)

def rank (i : Fin r) := (e i).1

def perm (g : Fin 3) : Equiv.Perm (Fin r) := e.trans ((p.dest g).trans e.symm)

def routing (g g' : Fin 3) : Map r :=
  fun i => if i = 2 then (perm p e g).symm else if i = 3 then (perm p e g').symm
    else Equiv.refl _

theorem dest (g : Fin 3) (i : Fin r) : rank e (perm p e g i) = (p.dest g (e i)).1 := by
  simp [rank,perm]

theorem same_class (cls : ∀ i, i.val < Q ↔ (rank e i).val < q)
    (g g' : Fin 3) (x y : Fin r)
    (h : (perm p e g).symm x = (perm p e g').symm y) : x.val < Q ↔ y.val < Q := by
  let i := (perm p e g).symm x
  have he : (perm p e g i).val < Q ↔ (perm p e g' i).val < Q := by
    rw [cls, cls, dest, dest]
    exact Plan.sameClass v p g g' (e i)
  have ex : perm p e g i = x := Equiv.apply_symm_apply _ _
  have ey : perm p e g' i = y := by unfold i; rw [h, Equiv.apply_symm_apply]
  rwa [ex, ey] at he

theorem change_move (ρ σ : Map r) (b : Fin 4)
    (same : ∀ a, a ≠ b → σ a = ρ a)
    (compatible : ∀ x y, ρ b x = σ b y → (x.val < Q ↔ y.val < Q)) :
    Move Q U ⟨b, .change⟩ (normal U ρ) (normal U σ) := by
  refine ⟨?_, fun a ha => ⟨same a ha, rfl⟩, ?_, normal_valid U σ⟩
  · intro a x
    simp [normal, Act.height]
  · intro a x y h
    change ρ a x = σ a y at h
    by_cases h' : a = b
    · subst a
      simp [Act.delay, shift, Ranks.classCode, compatible x y h]
    · rw [same a h'] at h
      rw [(ρ a).injective h]

private theorem sync_path (cls : ∀ i, i.val < Q ↔ (rank e i).val < q) (g g' : Fin 3) :
    Path Q U (normal U (routing p e g g)) ((sync m).map (step (rank e)))
      (normal U (routing p e g' g')) := by
  change Path Q U _ (sync r) _
  unfold sync
  refine .cons (G:=normal U (routing p e g' g)) ?_ (.cons ?_ (.nil _))
  · apply change_move
    · intro a ha
      simp [routing, ha]
    · exact same_class p e cls g g'
  · apply change_move
    · intro a ha
      simp [routing, ha]
    · exact same_class p e cls g g'

private theorem loop_map {F : Frame r} (js : List ℕ) (body : ℕ → Code m)
    (ok : ∀ i, Path Q U F ((body i).map (step (rank e))) F) :
    Path Q U F ((js.flatMap body).map (step (rank e))) F := by
  induction js with
  | nil => exact .nil _
  | cons i js ih =>
    rw [List.flatMap_cons, List.map_append]
    exact (ok i).append ih

private theorem compare (hu : 6 ≤ U) (ρ : Map r) (a b : Fin 4)
    (adj : a.val+1 = b.val ∨ b.val+1 = a.val) (f g : Bit m)
    (fits : ∀ x y, ρ a x = ρ b y → f.get (rank e x) ≤ g.get (rank e y)) :
    Path Q U (normal U ρ) ((test a b f g).map (step (rank e))) (normal U ρ) :=
  test_path hu ρ a b adj (bit _ f) (bit _ g) fits

private theorem enter_path (hu : 6 ≤ U) (ρ : Map r) (L : ℕ) (a b : Fin 4)
    (adj : a.val+1 = b.val ∨ b.val+1 = a.val) (same : ρ a = ρ b) :
    Path Q U (normal U ρ) ((enter m L a b).map (step (rank e))) (normal U ρ) := by
  unfold enter
  apply loop_map
  intro j
  apply compare e hu ρ b a adj.symm
  intro x y he
  rw [same] at he
  rw [(ρ b).injective he]

private theorem leave_path (hu : 6 ≤ U) (ρ : Map r) (L : ℕ) (a b : Fin 4)
    (adj : a.val+1 = b.val ∨ b.val+1 = a.val) (same : ρ a = ρ b) :
    Path Q U (normal U ρ) ((leave m L a b).map (step (rank e))) (normal U ρ) := by
  unfold leave
  apply loop_map
  intro j
  apply compare e hu ρ a b adj
  intro x y he
  rw [same] at he
  rw [(ρ b).injective he]

private theorem phase_path (hu : 6 ≤ U) (L : ℕ) (g : Fin 3) :
    Path Q U (normal U (routing p e g g)) ((phase v W L g).map (step (rank e)))
      (normal U (routing p e g g)) := by
  let ρ := routing p e g g
  have reports (j : ℕ) (x y : Fin r) (room : ρ 1 x = ρ 2 y) :
      (report v g j).get (rank e x) = (report W g j).get (rank e y) := by
    change x = (perm p e g).symm y at room
    have eq : W g (rank e (perm p e g x)) = v g (rank e x) := by
      rw [dest]
      exact p.reports g (e x)
    have hxy : perm p e g x = y := by rw [room, Equiv.apply_symm_apply]
    rw [hxy] at eq
    simp [Bit.get, report, eq]
  have values_ok : Path Q U (normal U ρ) ((values v W L g).map (step (rank e)))
      (normal U ρ) := by
    unfold values
    apply loop_map
    intro j
    rw [both, List.map_append]
    apply Path.append (G:=normal U ρ)
    · apply compare e hu ρ 1 2 (by decide)
      exact fun x y h => (reports _ x y h).le
    · apply compare e hu ρ 2 1 (by decide)
      exact fun x y h => (reports _ y x h.symm).ge
  rw [phase, List.map_append, List.map_append]
  exact ((enter_path e hu ρ L 2 3 (by decide) rfl).append values_ok).append
    (leave_path e hu ρ L 2 3 (by decide) rfl)

theorem program_path (cls : ∀ i, i.val < Q ↔ (rank e i).val < q)
    (hu : 6 ≤ U) (L : ℕ) :
    Path Q U (normal U (routing p e 0 0)) ((program v W L).map (step (rank e)))
      (normal U (routing p e 2 2)) := by
  have h := enter_path (Q:=Q) e hu (routing p e 0 0) L 1 0 (by decide) rfl
  have h₀ := (h.append (phase_path p e hu L 0)).append (sync_path p e cls 0 1)
  have h₁ := (h₀.append (phase_path p e hu L 1)).append (sync_path p e cls 1 2)
  simpa only [program, List.map_append] using (h₁.append (phase_path p e hu L 2)).append
    (leave_path e hu (routing p e 2 2) L 1 0 (by decide) rfl)

include p in
theorem layout (cls : ∀ i, i.val < Q ↔ (rank e i).val < q)
    (L : ℕ) (hm : 0 < m) (hr : 0 < r) (hu : 6 ≤ U) :
    Nonempty (((compile (program v W L) q U hm hu).byRank (rank e)).tape.Layout r (4*U)) := by
  obtain ⟨s⟩ := (program_path p e cls hu L).seating hr hu
  exact repeated (rank e) _ hm hr hu cls s

end DSA.Hardness.Tests.Copies
