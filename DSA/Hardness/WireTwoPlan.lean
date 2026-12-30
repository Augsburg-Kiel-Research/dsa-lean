/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireTwoActions
public import DSA.Hardness.WireEmit
public import DSA.Hardness.WirePlan

@[expose] public section

namespace DSA.Hardness.Wire.TwoCode
open Two
open Code (Agrees)

variable {m q U L : ℕ} (a : Fin 4) (x : Fin m)
    (v W : Fin 3 → Fin m → Fin q) (f : ℕ → ℕ → ℕ × ℕ)

theorem run_eq (h : Agrees v W f) :
    (steps (program v W L)).map (encode a x q U) =
      run L m q U a.val x.val (fun g => f g x.val) := by
  simp only [program,steps_append,List.map_append,enter_eq,phase_eq,sync_eq,leave_eq,run]
  have e₀ : f 0 x.val = ((v 0 x).val,(W 0 x).val) := h 0 x
  have e₁ : f 1 x.val = ((v 1 x).val,(W 1 x).val) := h 1 x
  have e₂ : f 2 x.val = ((v 2 x).val,(W 2 x).val) := h 2 x
  rw [e₀,e₁,e₂]
  rfl

theorem faithful (h : Agrees v W f) (hm : 0 < m) (hu : 3 ≤ U) :
    Faithful (compile (steps (program v W L)) q U hm hu) (plan L m q U f) := by
  constructor
  · intro j i
    unfold plan
    rw [← run_eq j i v W f h]
    simp only [List.length_append,List.length_map,List.length_range,compile_last]
    omega
  · intro j i n hn
    rw [compile_last] at hn
    have e : plan L m q U f j.val i.val =
        (List.range 17).map (first U j.val) ++ (steps (program v W L)).map (encode j i q U) := by
      rw [plan,run_eq j i v W f h]
    have lt : n < (plan L m q U f j.val i.val).length := by
      rw [e,List.length_append,List.length_map,List.length_range,List.length_map]
      omega
    rw [Pulse.atStep,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt,Option.getD_some]
    simp only [e]
    by_cases small : n < 17
    · rw [List.getElem_append_left (by simpa using small)]
      simp only [List.getElem_map,List.getElem_range,first_eq U n j small,compile,small,↓reduceIte]
    · have l : n-17 < (steps (program v W L)).length := by omega
      rw [List.getElem_append_right (by simp;omega)]
      simp only [List.length_map,List.length_range,List.getElem_map,compile,small,↓reduceIte,
        action_eq _ _ l,encode]

theorem emitted (h : Agrees v W f) (hm : 0 < m) (hu : 3 ≤ U) :
    Prints (job (compile (steps (program v W L)) q U hm hu).tape)
      (make (84*L+21) m (plan L m q U f)) := by
  have E := (faithful (L := L) v W f h hm hu).make
  rw [program_checkpoints] at E
  exact E

end DSA.Hardness.Wire.TwoCode
