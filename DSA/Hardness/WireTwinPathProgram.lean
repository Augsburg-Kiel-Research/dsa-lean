/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireTwinPathTrack

@[expose] public section

/-!
# Certifying the program for the repeated ranks

The two coordinate roles use the inverse destinations of the plan.
At the first change only the first of them has switched. At the second
change they again use the same permutation.
-/

namespace DSA.Hardness.Wire.Twin
open Tests Tests.Copies
open Tests.Frame (Map normal)

variable {m q k r Q U : ℕ} {v W : Fin 3 → Fin m → Fin q}
    (p : Plan v W k) (e : Fin r ≃ Fin m × Fin k) {f : Reports} {back : Back}

def Routes (back : Back) : Prop :=
  ∀ (g : Fin 3) (x : Fin r), back g.val x.val = ((perm p e g).symm x).val

theorem home_eq (hb : Routes p e back) (a : Fin 4) (x : Fin r) (g g' : Fin 3) :
    home a.val x.val (back g.val x.val) (back g'.val x.val) =
      (routing p e g g' a x).val := by
  rw [hb g x,hb g' x]
  fin_cases a <;> rfl

private theorem trace_sync (cls : ∀ i, i.val < Q ↔ (rank e i).val < q)
    (hb : Routes p e back) (g g' : Fin 3) :
    Trace Q U (normal U (routing p e g g)) ((Tests.sync m).map (step (rank e)))
      (normal U (routing p e g' g')) (fun a x =>
        sync U a.val x.val (back g.val x.val) (back g'.val x.val)) := by
  have two : Frame.Move Q U ⟨2,.change⟩ (normal U (routing p e g g))
      (normal U (routing p e g' g)) := by
    apply change_move
    · intro a ha
      simp [routing,ha]
    · exact same_class p e cls g g'
  have three : Frame.Move Q U ⟨3,.change⟩ (normal U (routing p e g' g))
      (normal U (routing p e g' g')) := by
    apply change_move
    · intro a ha
      simp [routing,ha]
    · exact same_class p e cls g g'
  apply (Trace.cons two (.cons three (.nil _))).congr
  intro a x
  rw [sync,home_eq p e hb a x g' g,home_eq p e hb a x g' g']
  rfl

private theorem trace_compare (hu : 6 ≤ U) (ρ : Map r) (b c : Fin 4)
    (adj : b.val+1 = c.val ∨ c.val+1 = b.val) (u v : Bit m)
    (fits : ∀ x y, ρ b x = ρ c y → u.get (rank e x) ≤ v.get (rank e y)) :
    Trace Q U (normal U ρ) ((Tests.test b c u v).map (step (rank e))) (normal U ρ)
      (fun a x => test U a.val (ρ a x).val b.val c.val (u.get (rank e x)) (v.get (rank e x))) :=
  trace_test hu ρ b c adj (bit _ u) (bit _ v) fits

private theorem trace_enter (hu : 6 ≤ U) (ρ : Map r) (L : ℕ) (b c : Fin 4)
    (adj : b.val+1 = c.val ∨ c.val+1 = b.val) (same : ρ b = ρ c) :
    Trace Q U (normal U ρ) ((Tests.enter m L b c).map (step (rank e))) (normal U ρ)
      (fun a x => enter L U a.val (ρ a x).val (rank e x).val b.val c.val) := by
  simp only [Tests.enter,List.map_flatMap,enter]
  apply Trace.loop
  intro j
  apply trace_compare e hu ρ c b adj.symm
  intro x y he
  rw [same] at he
  rw [(ρ c).injective he]

private theorem trace_leave (hu : 6 ≤ U) (ρ : Map r) (L : ℕ) (b c : Fin 4)
    (adj : b.val+1 = c.val ∨ c.val+1 = b.val) (same : ρ b = ρ c) :
    Trace Q U (normal U ρ) ((Tests.leave m L b c).map (step (rank e))) (normal U ρ)
      (fun a x => leave L U a.val (ρ a x).val (rank e x).val b.val c.val) := by
  simp only [Tests.leave,List.map_flatMap,leave]
  apply Trace.loop
  intro j
  apply trace_compare e hu ρ b c adj
  intro x y he
  rw [same] at he
  rw [(ρ c).injective he]

private theorem trace_phase (hu : 6 ≤ U) (L : ℕ) (g : Fin 3) :
    Trace Q U (normal U (routing p e g g)) ((Tests.phase v W L g).map (step (rank e)))
      (normal U (routing p e g g)) (fun a x =>
        phase L U a.val (routing p e g g a x).val (rank e x).val
          (v g (rank e x)).val (W g (rank e x)).val) := by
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
  have val_ok : Trace Q U (normal U ρ) ((Tests.values v W L g).map (step (rank e)))
      (normal U ρ) (fun a x => (List.range L).flatMap (fun j =>
        both U a.val (ρ a x).val (v g (rank e x)).val (W g (rank e x)).val (L-(j+1)))) := by
    simp only [Tests.values,List.map_flatMap]
    apply Trace.loop
    intro j
    rw [Tests.both,List.map_append]
    exact (trace_compare e hu ρ 1 2 (by decide) _ _ (fun x y h => (reports _ x y h).le)).append
      (trace_compare e hu ρ 2 1 (by decide) _ _ (fun x y h => (reports _ y x h.symm).ge))
  rw [Tests.phase,List.map_append,List.map_append]
  exact ((trace_enter e hu ρ L 2 3 (by decide) rfl).append val_ok).append
    (trace_leave e hu ρ L 2 3 (by decide) rfl)

theorem trace_program (cls : ∀ i, i.val < Q ↔ (rank e i).val < q)
    (hu : 6 ≤ U) (L : ℕ) (h : Code.Agrees v W f) (hb : Routes p e back) :
    Trace Q U (normal U (routing p e 0 0)) ((program v W L).map (step (rank e)))
      (normal U (routing p e 2 2)) (fun a x =>
        run L U a.val (rank e x).val x.val (fun g => f g (rank e x).val) (fun g => back g x.val)) := by
  have start := trace_enter (Q:=Q) e hu (routing p e 0 0) L 1 0 (by decide) rfl
  have h₀ := (start.append (trace_phase p e hu L 0)).append (trace_sync p e cls hb 0 1)
  have h₁ := (h₀.append (trace_phase p e hu L 1)).append (trace_sync p e cls hb 1 2)
  have tr := (h₁.append (trace_phase p e hu L 2)).append
    (trace_leave e hu (routing p e 2 2) L 1 0 (by decide) rfl)
  simp only [program,List.map_append]
  apply tr.congr
  intro a x
  have he (g : Fin 3) := h g (rank e x)
  have hr (g : Fin 3) := home_eq p e hb a x g g
  simp only [run]
  erw [he 0,hr 0,he 1,hr 1,he 2,hr 2]
  rfl

end DSA.Hardness.Wire.Twin
