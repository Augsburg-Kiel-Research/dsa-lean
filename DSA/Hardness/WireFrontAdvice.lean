/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.FrontTime

@[expose] public section

/-!
# Canonical addresses for the separating prefix

Annotate each row as it is printed. The initial address is read off the
head chain. Later pieces use the address of the parent plus a fixed
multiple of the new unit. Erasing all annotations gives the ordinary
printer's list in exactly the same order, including repeated rows.
-/

namespace DSA.Hardness.Wire

namespace Front.Placed
open Spacing.Division (offset)

abbrev Row := Item × ℕ
abbrev State := ℕ × ℕ × List Row

def start (h a : ℕ) : List Row :=
  [(root a,0*a)] ++ (((List.range h).map (fun i => (due a i,(14*i+7)*a))) ++
    ((List.range h).product kinds).map (fun p => (entry h a p.1 p.2,(14*p.1+offset p.2)*a)))

theorem start_spec (h : ℕ) {a : ℕ} (ha : 0 < a) :
    Prints (fun j => (item (Prefix.head h ha) j,Head.Timed.home j*a)) (start h a) := by
  have one : Prints (fun _ : Unit => (root a,0*a)) [(root a,0*a)] :=
    ⟨[()],by simp,by simp,rfl⟩
  have g := Prints.range h
  have table := (g.product kinds_spec).map (fun p => (entry h a p.1 p.2,(14*p.1+offset p.2)*a))
  refine (one.append ((g.map (fun i => (due a i,(14*i+7)*a))).append table)).congr ?_
  rintro (⟨⟩ | i | ⟨i,k⟩)
  · rfl
  · rfl
  · cases k <;> rfl

def grow (t a : ℕ) (l : List Row) : List Row :=
  l.map (fun v => (old t v.1,v.2)) ++
    ((l.filter (active t ∘ Prod.fst)).product pieces).map
      (fun p => (child t a p.1.1 p.2,p.1.2 + offset p.2.val*a))

theorem grow_spec {J : Type} {P : Prefix J} {y : J → ℕ} {l : List Row}
    (hl : Prints (fun j => (item P j,y j)) l) {a : ℕ} (ha : 0 < a) :
    Prints (fun j => (item (P.extend ha) j,P.home a y j)) (grow P.T a l) := by
  have terminal := hl.select (active P.T ∘ Prod.fst) (fun j => P.stop j = P.T+1)
    (fun j => by change decide (P.stop j = P.T+1) = true ↔ _; exact Iff.of_eq decide_eq_true_eq)
  have table := (terminal.product pieces_spec).map
    (fun p => (child P.T a p.1.1 p.2,p.1.2 + offset p.2.val*a))
  refine ((hl.map (fun v => (old P.T v.1,v.2))).append table).congr ?_
  rintro (j | ⟨j,k⟩) <;> rfl

def initial (h a : ℕ) : State := (5*h,a,start h a)

def step (s : State) : State := (s.1+8,s.2.1/3,grow s.1 (s.2.1/3) s.2.2)

def run (h d a : ℕ) := step^[d] (initial h (3^d*a))

theorem spec (h d : ℕ) {a : ℕ} (ha : 0 < a) :
    let b := Prefix.build h d a ha
    (run h d a).1 = b.P.T ∧ (run h d a).2.1 = a ∧
    Prints (fun j => (item b.P j,b.y j)) (run h d a).2.2 := by
  induction d generalizing a with
  | zero =>
    rw [run,pow_zero,one_mul,Function.iterate_zero_apply]
    exact ⟨rfl,rfl,start_spec h ha⟩
  | succ d ih =>
    have eq : run h (d+1) a = step (run h d (3*a)) := by
      rw [run,run,pow_succ,Nat.mul_assoc,Function.iterate_succ_apply']
    obtain ⟨t,u,g⟩ := ih (a := 3*a) (by omega)
    rw [eq,step,t,u,Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    exact ⟨rfl,rfl,grow_spec g ha⟩

def erase (s : State) : Front.State := (s.1,s.2.1,s.2.2.map Prod.fst)

theorem erase_initial (h a : ℕ) : erase (initial h a) = Front.initial h a := by
  simp [erase,initial,Front.initial,start,Front.start,Function.comp_def]

theorem erase_step (s : State) : erase (step s) = Front.step (erase s) := by
  simp only [erase,step,Front.step,grow,Front.grow,List.map_append,List.map_map,List.filter_map,
    List.product,List.map_flatMap,List.flatMap_map,Function.comp_def]

theorem erase_stages (h a i : ℕ) : erase (step^[i] (initial h a)) =
    Front.step^[i] (Front.initial h a) := by
  induction i with
  | zero => exact erase_initial _ _
  | succ i ih => rw [Function.iterate_succ_apply',erase_step,ih,Function.iterate_succ_apply']

end Front.Placed

def frontAdvice (h d a : ℕ) : List (Item × ℕ) := (Front.Placed.run h d a).2.2

theorem frontAdvice_spec (h d : ℕ) {a : ℕ} (ha : 0 < a) :
    Prints (fun j => (item (Prefix.build h d a ha).P j,(Prefix.build h d a ha).y j))
      (frontAdvice h d a) :=
  (Front.Placed.spec h d ha).2.2

theorem frontAdvice_map (h d a : ℕ) : (frontAdvice h d a).map Prod.fst = front h d a :=
  congrArg (fun s => s.2.2) (Front.Placed.erase_stages h (3^d*a) d)

end DSA.Hardness.Wire
