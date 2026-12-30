/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.TwoSeatCompare

@[expose] public section

/-!
## Routing the two-height tests

For each coordinate both coordinate roles use the destinations from the
plan. All copies stay in their class when the coordinate changes. This
allows the roles to change permutations one at a time.
-/

namespace DSA.Hardness.Two.Frame
open Tests (Bit report)

variable {m q k h : ℕ} {v W : Fin 3 → Fin m → Fin q} (p : Plan v W k)

def route (g g' : Fin 3) : Routing m k :=
  fun i => if i = 2 then (p.dest g).symm else if i = 3 then (p.dest g').symm
    else Equiv.refl _

private theorem same_class (g g' : Fin 3) (x y : Index m k)
    (e : (p.dest g).symm x = (p.dest g').symm y) : x.1.val < q ↔ y.1.val < q := by
  have he := Plan.sameClass v p g g' ((p.dest g).symm x)
  rwa [Equiv.apply_symm_apply, e, Equiv.apply_symm_apply] at he

private theorem change_move (hh : 3 ≤ h) (ρ σ : Routing m k) (b : Fin 4)
    (d : ℕ) (height : SwapTable.base h b = h+d) (same : ∀ a, a ≠ b → σ a = ρ a)
    (compatible : ∀ x y, ρ b x = σ b y → (x.1.val < q ↔ y.1.val < q)) :
    Move q h ⟨b, fun _ => d, true⟩ (normal h ρ) (normal h σ) := by
  refine ⟨?_, fun a ha => ⟨same a ha, rfl⟩, ?_, initial_valid hh σ 0⟩
  · intro a x
    change SwapTable.base h a = if a = b then h+d else SwapTable.base h a
    by_cases e : a = b <;> simp [e, height]
  · intro a x y he
    change ρ a x = σ a y at he
    by_cases e : a = b
    · subst a
      simp [Change.delay, Tests.shift, Ranks.classCode, compatible x y he]
    · rw [same a e] at he
      rw [(ρ a).injective he]

private theorem switch_path (hh : 3 ≤ h) (g g' : Fin 3) :
    Path q h (normal h (route p g g)) (steps [.link]) (normal h (route p g' g')) := by
  change Path q h _ (switch m) _
  unfold switch
  refine .cons (G:=normal h (route p g' g)) ?_ (.cons ?_ (.nil _))
  · apply change_move hh _ _ 2 1 rfl
    · intro a ha
      simp [route, ha]
    · exact same_class p g g'
  · apply change_move hh _ _ 3 0 rfl
    · intro a ha
      simp [route, ha]
    · exact same_class p g g'

private theorem enter_path (hh : 3 ≤ h) (ρ : Routing m k) (L : ℕ) (a b : Fin 4)
    (adj : a.val+1 = b.val ∨ b.val+1 = a.val) (same : ρ a = ρ b) :
    Path q h (normal h ρ) (steps (enter m L a b)) (normal h ρ) := by
  unfold enter
  apply loop_one
  intro j
  apply check_path hh ρ b a adj.symm
  intro x y he
  rw [same] at he
  rw [(ρ b).injective he]

private theorem leave_path (hh : 3 ≤ h) (ρ : Routing m k) (L : ℕ) (a b : Fin 4)
    (adj : a.val+1 = b.val ∨ b.val+1 = a.val) (same : ρ a = ρ b) :
    Path q h (normal h ρ) (steps (leave m L a b)) (normal h ρ) := by
  unfold leave
  apply loop_one
  intro j
  apply check_path hh ρ a b adj
  intro x y he
  rw [same] at he
  rw [(ρ b).injective he]

private theorem phase_path (hh : 3 ≤ h) (L : ℕ) (g : Fin 3) :
    Path q h (normal h (route p g g)) (steps (phase v W L g)) (normal h (route p g g)) := by
  let ρ := route p g g
  have reports (j : ℕ) (x y : Index m k) (room : ρ 1 x = ρ 2 y) :
      (report v g j).get x.1 = (report W g j).get y.1 := by
    change x = (p.dest g).symm y at room
    have e := p.reports g x
    have hxy : p.dest g x = y := by rw [room, Equiv.apply_symm_apply]
    rw [hxy] at e
    simp [Bit.get, report, e]
  have ok (j : ℕ) : Path q h (normal h ρ) (steps (both v W g j)) (normal h ρ) := by
    have pos := check_path (q:=q) hh ρ 1 2 (by decide) (report v g j) (report W g j)
      (fun x y e => (reports j x y e).le)
    have neg := check_path (q:=q) hh ρ 2 1 (by decide) (report W g j) (report v g j)
      (fun x y e => (reports j y x e.symm).ge)
    simpa only [steps, both, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      using pos.append neg
  have vals := loop (List.range L) (fun j => both v W g (L-(j+1))) (fun j => ok _)
  exact ((enter_path hh ρ L 2 3 (by decide) rfl).join vals).join
    (leave_path hh ρ L 2 3 (by decide) rfl)

theorem program_path (hh : 3 ≤ h) (L : ℕ) :
    Path q h (normal h (route p 0 0)) (steps (program v W L)) (normal h (route p 2 2)) := by
  have init := enter_path (q:=q) hh (route p 0 0) L 1 0 (by decide) rfl
  have h₀ := (init.join (phase_path p hh L 0)).join (switch_path p hh 0 1)
  have h₁ := (h₀.join (phase_path p hh L 1)).join (switch_path p hh 1 2)
  exact (h₁.join (phase_path p hh L 2)).join
    (leave_path hh (route p 2 2) L 1 0 (by decide) rfl)

end DSA.Hardness.Two.Frame
