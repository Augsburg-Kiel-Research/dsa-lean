/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireTwinPath
public import DSA.Hardness.BisectFormulaPath
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Certifying a table of checkpoint coordinates

A trace records one point after each move for each role and rank.
The geometric moves are exactly those of the placement proof.
-/

namespace DSA.Hardness.Wire.Twin
open Tests Tests.Frame

variable {m q U : ℕ}

def point (F : Frame m) (a : Fin 4) (x : Fin m) : Point :=
  ((F.home a x).val,F.offset a x)

abbrev Table (m : ℕ) := Fin 4 → Fin m → List Point

inductive Trace (q U : ℕ) : Frame m → Tests.Code m → Frame m → Table m → Prop
  | nil (F : Frame m) : Trace q U F [] F (fun _ _ => [])
  | cons {F G H : Frame m} {s : Act m} {l : Tests.Code m} {t : Table m} :
      Move q U s F G → Trace q U G l H t →
      Trace q U F (s::l) H (fun a x => point G a x :: t a x)

namespace Trace
variable {F G H : Frame m} {l l' : Tests.Code m} {t t' : Table m}

theorem append (p : Trace q U F l G t) (p' : Trace q U G l' H t') :
    Trace q U F (l ++ l') H (fun a x => t a x ++ t' a x) := by
  induction p with
  | nil => exact p'
  | cons move _ ih => exact .cons move (ih p')

theorem congr (p : Trace q U F l G t) (eq : ∀ a x, t a x = t' a x) :
    Trace q U F l G t' := by
  rwa [show t' = t from (funext fun a => funext (eq a)).symm]

theorem loop (js : List ℕ) (body : ℕ → Tests.Code m) (rows : ℕ → Table m)
    (ok : ∀ j, Trace q U F (body j) F (rows j)) :
    Trace q U F (js.flatMap body) F (fun a x => js.flatMap (fun j => rows j a x)) := by
  induction js with
  | nil => exact .nil _
  | cons i js ih => exact (ok i).append ih

theorem frames (p : Trace q U F l G t) :
    ∃ f : ℕ → Frame m, f 0 = F ∧
      (∀ n s, l[n]? = some s → Move q U s (f n) (f (n+1))) ∧
      ∀ n, n < l.length → ∀ a x, (t a x)[n]? = some (point (f (n+1)) a x) := by
  induction p with
  | nil F =>
    exact ⟨fun _ => F,rfl,fun _ _ he => by simp at he,fun _ hn => by simp at hn⟩
  | @cons F G H s l t move _ ih =>
    obtain ⟨f,hf,moves,pts⟩ := ih
    refine ⟨fun n => Nat.casesOn n F f,rfl,?_,?_⟩
    · rintro (n|n) u hu
      · simp at hu
        subst u
        change Move q U s F (f 0)
        rwa [hf]
      · exact moves n u (by simpa using hu)
    · rintro (n|n) hn a x
      · change some (point G a x) = some (point (f 0) a x)
        rw [hf]
      · exact pts n (by simpa using hn) a x

end Trace

theorem trace_test (hu : 6 ≤ U) (ρ : Map m) (b c : Fin 4)
    (adj : b.val+1 = c.val ∨ c.val+1 = b.val) (f g : Bit m)
    (fits : ∀ x y, ρ b x = ρ c y → f.get x ≤ g.get y) :
    Trace q U (normal U ρ) (Tests.test b c f g) (normal U ρ)
      (fun a x => test U a.val (ρ a x).val b.val c.val (f.get x) (g.get x)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := test_moves (q := q) hu ρ b c adj f g fits
  have tr := Trace.cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ (.nil _))))
  apply tr.congr
  intro a x
  simp only [point,Frame.transfer,normal,test,slide,Fin.ext_iff]

theorem first_eq (U n : ℕ) (a : Fin 4) : first U a.val n = StartTable.offset U n a := by
  fin_cases a <;> rfl

end DSA.Hardness.Wire.Twin
