/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.TestSeatCompare
public import DSA.Hardness.Routing

@[expose] public section

/-!
## A path of placements for the complete three-height program

Rooms are indexed by triples. The two triple roles keep that index
throughout. Each coordinate role uses the inverse of the plan's
destination permutation. During a class change one of them uses
the new destination while the other still uses the old one.
-/

namespace DSA.Hardness.Tests.Frame

variable {m q U : ℕ} {v W : Fin 3 → Fin m → Fin q}

def singleCopy (m : ℕ) : Fin m ≃ Fin m × Fin 1 :=
  ⟨fun i => (i,0), Prod.fst, fun _ => rfl, fun _ => Prod.ext rfl (Subsingleton.elim _ _)⟩

variable (p : Plan v W 1)

def perm (g : Fin 3) : Equiv.Perm (Fin m) :=
  (singleCopy m).trans ((p.dest g).trans (singleCopy m).symm)

def routing (g g' : Fin 3) : Map m :=
  fun i => if i = 2 then (perm p g).symm else if i = 3 then (perm p g').symm
    else Equiv.refl _

private theorem same_class (g g' : Fin 3) (x y : Fin m)
    (h : (perm p g).symm x = (perm p g').symm y) : x.val < q ↔ y.val < q := by
  let r := (perm p g).symm x
  have he : (perm p g r).val < q ↔ (perm p g' r).val < q :=
    Plan.sameClass v p g g' (r,0)
  have ex : perm p g r = x := Equiv.apply_symm_apply _ _
  have ey : perm p g' r = y := by unfold r; rw [h, Equiv.apply_symm_apply]
  rwa [ex, ey] at he

private theorem change_move (ρ σ : Map m) (b : Fin 4)
    (same : ∀ a, a ≠ b → σ a = ρ a)
    (compatible : ∀ x y, ρ b x = σ b y → (x.val < q ↔ y.val < q)) :
    Move q U ⟨b, .change⟩ (normal U ρ) (normal U σ) := by
  refine ⟨?_, fun a ha => ⟨same a ha, rfl⟩, ?_, normal_valid U σ⟩
  · intro a x
    simp [normal, Act.height]
  · intro a x y h
    change ρ a x = σ a y at h
    by_cases e : a = b
    · subst a
      simp [Act.delay, shift, Ranks.classCode, compatible x y h]
    · rw [same a e] at h
      rw [(ρ a).injective h]

private theorem sync_path (g g' : Fin 3) :
    Path q U (normal U (routing p g g)) (sync m) (normal U (routing p g' g')) := by
  unfold sync
  refine .cons (G:=normal U (routing p g' g)) ?_ (.cons ?_ (.nil _))
  · apply change_move
    · intro a ha
      simp [routing, ha]
    · exact same_class p g g'
  · apply change_move
    · intro a ha
      simp [routing, ha]
    · exact same_class p g g'

private theorem enter_path (hu : 6 ≤ U) (ρ : Map m) (L : ℕ) (a b : Fin 4)
    (adj : a.val+1 = b.val ∨ b.val+1 = a.val) (same : ρ a = ρ b) :
    Path q U (normal U ρ) (enter m L a b) (normal U ρ) := by
  unfold enter
  apply loop
  intro j
  apply test_path hu ρ b a adj.symm
  intro x y he
  rw [same] at he
  rw [(ρ b).injective he]

private theorem leave_path (hu : 6 ≤ U) (ρ : Map m) (L : ℕ) (a b : Fin 4)
    (adj : a.val+1 = b.val ∨ b.val+1 = a.val) (same : ρ a = ρ b) :
    Path q U (normal U ρ) (leave m L a b) (normal U ρ) := by
  unfold leave
  apply loop
  intro j
  apply test_path hu ρ a b adj
  intro x y he
  rw [same] at he
  rw [(ρ b).injective he]

private theorem phase_path (hu : 6 ≤ U) (L : ℕ) (g : Fin 3) :
    Path q U (normal U (routing p g g)) (phase v W L g) (normal U (routing p g g)) := by
  let ρ := routing p g g
  have reports (j : ℕ) (x y : Fin m) (room : ρ 1 x = ρ 2 y) :
      (report v g j).get x = (report W g j).get y := by
    change x = (perm p g).symm y at room
    have e : W g (perm p g x) = v g x := p.reports g (x,0)
    have hxy : perm p g x = y := by rw [room, Equiv.apply_symm_apply]
    rw [hxy] at e
    simp [Bit.get, report, e]
  have values_ok : Path q U (normal U ρ) (values v W L g) (normal U ρ) := by
    unfold values
    apply loop
    intro j
    unfold both
    apply Path.append (G:=normal U ρ)
    · apply test_path hu ρ 1 2 (by decide)
      exact fun x y h => (reports _ x y h).le
    · apply test_path hu ρ 2 1 (by decide)
      exact fun x y h => (reports _ y x h.symm).ge
  exact ((enter_path hu ρ L 2 3 (by decide) rfl).append values_ok).append
    (leave_path hu ρ L 2 3 (by decide) rfl)

theorem program_path (hu : 6 ≤ U) (L : ℕ) :
    Path q U (normal U (routing p 0 0)) (program v W L) (normal U (routing p 2 2)) := by
  have h := enter_path (q:=q) hu (routing p 0 0) L 1 0 (by decide) rfl
  have h₀ := (h.append (phase_path p hu L 0)).append (sync_path p 0 1)
  have h₁ := (h₀.append (phase_path p hu L 1)).append (sync_path p 1 2)
  exact (h₁.append (phase_path p hu L 2)).append
    (leave_path hu (routing p 2 2) L 1 0 (by decide) rfl)

end DSA.Hardness.Tests.Frame
