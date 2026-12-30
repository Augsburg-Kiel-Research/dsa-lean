/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityTimeSpec
public import DSA.Hardness.FrontTime

@[expose] public section

/-!
# Printing the middle of the odd-arity construction

A block initially contributes one red parent. In every round the old
records are kept, adjusting the final departure time of the blue parents,
and each terminal parent contributes a copy of the local head schedule.
The tag of each local record indicates whether it keeps the parent's color.
-/

namespace DSA.Hardness.Arity
open Wire

namespace Emit
open Spacing.Division (Kind)
open Spacing.Division.Kind

def weight (v : ℕ) : Kind → ℕ
  | .parent => 63 + v
  | .ten => 30
  | .eleven => 33 + v
  | .first | .last => 21
  | .second => 21 + v
  | .three => 9
  | .four => 12

def extra (r i : ℕ) : ℕ := if i < iters r then 1 else 0

def due (r i : ℕ) : Item := (1,1+(5*i+1),41+extra r i,true)

def entry (r i : ℕ) (k : Kind) : Item :=
  (1+(5*i+Head.Timed.birth k),1+Front.releaseAt (iters r+1) i k,
    weight (extra r i) k,decide (k ≠ last))

def table (r : ℕ) : List Item :=
  [(1,2,22,true)] ++ (((List.range (iters r+1)).map (due r)) ++
    ((List.range (iters r+1)).product Front.kinds).map (fun p => entry r p.1 p.2))

theorem table_spec (r : ℕ) :
    Prints (fun p : Piece r => (arrival p,leaving p,units p,color true p)) (table r) := by
  have one : Prints (fun _ : Unit => ((1,2,22,true) : Item)) [(1,2,22,true)] :=
    ⟨[()],by simp,by simp,rfl⟩
  have g := Prints.range (iters r+1)
  have tail := (g.product Front.kinds_spec).map (fun p => entry r p.1 p.2)
  refine (one.append ((g.map (due r)).append tail)).congr ?_
  rintro (⟨⟩ | i | ⟨i,k⟩)
  · rfl
  · rfl
  · cases k <;> rfl

def old (r t : ℕ) (u : Item) : Item :=
  (u.1,if u.2.1 = t+1 then t + (if u.2.2.2 then 0 else span r) + 1 else u.2.1,
    u.2.2.1,u.2.2.2)

def child (r t b : ℕ) (u k : Item) : Item :=
  let base := t + if u.2.2.2 then 0 else span r
  (base + k.1,if k.2.1 = span r+1 then t+2*span r+1 else base + k.2.1,
    k.2.2.1*b,if k.2.2.2 then u.2.2.2 else !u.2.2.2)

def round (r t b : ℕ) (l : List Item) : List Item :=
  l.map (old r t) ++ ((l.filter (Front.active t)).product (table r)).map
    (fun p => child r t b p.1 p.2)

theorem round_spec {J : Type} {P : Prefix J} {l : List Item} (hl : Prints (item P) l)
    (r : ℕ) {b : ℕ} (hb : 0 < b) :
    Prints (item (extend P r hb)) (round r P.T b l) := by
  have terminal := hl.select (Front.active P.T) (fun j => P.stop j = P.T+1)
    (fun j => by change decide (P.stop j = P.T+1) = true ↔ _; exact Iff.of_eq decide_eq_true_eq)
  have tail := (terminal.product (table_spec r)).map (fun p => child r P.T b p.1 p.2)
  refine ((hl.map (old r P.T)).append tail).congr ?_
  rintro (j | ⟨j,p⟩)
  · rfl
  · have eq : (if color true p then P.red j.val else !P.red j.val) = color (P.red j.val) p := by
      rcases p with _ | _ | ⟨i,k⟩
      · rfl
      · rfl
      · cases k <;> rfl
    simp only [child, item, extend, Sum.elim_inr, newStop, survives, decide_eq_true_eq,
      base, eq]
    rfl

end Emit

def front (r : ℕ) : ℕ → ℕ → List Item
  | 0, b => ((List.range (2*r)).product (List.range r)).map (fun _ => (0,1,21*b,true))
  | t+1, b => Emit.round r ((5*r-3)*t) b (front r t (r*b))

theorem front_spec (r : ℕ) (hr : 7 ≤ r ∧ r%2=1) (t : ℕ) {b : ℕ} (hb : 0 < b) :
    Prints (item (build (Grid.Block r) r hr t b hb).P) (front r t b) := by
  induction t generalizing b with
  | zero =>
    exact ((Prints.range (2*r)).product (Prints.range r)).map (fun _ => (0,1,21*b,true))
  | succ t ih =>
    have h := Emit.round_spec (ih (b := r*b) (Nat.mul_pos (by omega) hb)) r hb
    rw [(specification (Grid.Block r) r hr t _).time] at h
    exact h

end DSA.Hardness.Arity
