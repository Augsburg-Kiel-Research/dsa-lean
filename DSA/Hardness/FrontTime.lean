/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Wire
public import DSA.Hardness.PrefixBuild

@[expose] public section

/-!
# Printing the separating prefix

At each stage the terminal rows are selected by their departure time.
Even when several terminal rows have identical fields, the list product
keeps one copy of each new request for every terminal parent.
-/

namespace DSA.Hardness.Wire
open Spacing.Division (Kind size)
open Spacing.Division.Kind

namespace Front

def kinds : List Kind := [parent,ten,eleven,first,three,second,four,last]
def pieces : List Prefix.Piece :=
  [⟨ten,by decide⟩,⟨eleven,by decide⟩,⟨first,by decide⟩,⟨three,by decide⟩,
   ⟨second,by decide⟩,⟨four,by decide⟩,⟨last,by decide⟩]

theorem kinds_spec : Prints id kinds :=
  ⟨kinds,by decide,by intro k; cases k <;> decide,rfl⟩

theorem pieces_spec : Prints id pieces := by
  refine ⟨pieces,by decide,?_,List.map_id _⟩
  rintro ⟨k,hk⟩
  cases k <;> first | contradiction | decide +revert

def releaseAt (h i : ℕ) : Kind → ℕ
  | parent => 5*i+2
  | ten => 5*i+3
  | eleven => 5*i+4
  | three | four => 5*i+5
  | second => 5*i+6
  | first | last => 5*h+1

def root (a : ℕ) : Item := (0,1,7*a,true)
def due (a i : ℕ) : Item := (0,5*i+1,14*a,true)
def entry (h a i : ℕ) (k : Kind) : Item :=
  (5*i+Head.Timed.birth k,releaseAt h i k,size k*a,decide (k ≠ last))

def start (h a : ℕ) : List Item :=
  [root a] ++ (((List.range h).map (due a)) ++
    ((List.range h).product kinds).map (fun p => entry h a p.1 p.2))

theorem start_spec (h : ℕ) {a : ℕ} (ha : 0 < a) :
    Prints (item (Prefix.head h ha)) (start h a) := by
  have one : Prints (fun _ : Unit => root a) [root a] := ⟨[()],by simp,by simp,rfl⟩
  have g := Prints.range h
  have table := (g.product kinds_spec).map (fun p => entry h a p.1 p.2)
  refine (one.append ((g.map (due a)).append table)).congr ?_
  rintro (⟨⟩ | i | ⟨i,k⟩)
  · rfl
  · rfl
  · cases k <;> rfl

def active (t : ℕ) (u : Item) := decide (u.2.1 = t+1)

def old (t : ℕ) (u : Item) : Item :=
  (u.1,if u.2.1 = t+1 then t + (if u.2.2.2 then 0 else 4) + 1 else u.2.1,
    u.2.2.1,u.2.2.2)

def child (t a : ℕ) (u : Item) (k : Prefix.Piece) : Item :=
  let base := t + if u.2.2.2 then 0 else 4
  (base + Prefix.arrival k,
    if Prefix.persistent k then t+9 else base + Prefix.leaving k,
    size k.val*a,if k.val = last then !u.2.2.2 else u.2.2.2)

def grow (t a : ℕ) (l : List Item) : List Item :=
  l.map (old t) ++ ((l.filter (active t)).product pieces).map
    (fun p => child t a p.1 p.2)

theorem grow_spec {J : Type} {P : Prefix J} {l : List Item} (hl : Prints (item P) l)
    {a : ℕ} (ha : 0 < a) : Prints (item (P.extend ha)) (grow P.T a l) := by
  have terminal := hl.select (active P.T) (fun j => P.stop j = P.T+1)
    (fun j => by change decide (P.stop j = P.T+1) = true ↔ _; exact Iff.of_eq decide_eq_true_eq)
  have table := (terminal.product pieces_spec).map (fun p => child P.T a p.1 p.2)
  refine ((hl.map (old P.T)).append table).congr ?_
  rintro (j | ⟨j,k⟩) <;> rfl

abbrev State := ℕ × ℕ × List Item

def initial (h a : ℕ) : State := (5*h,a,start h a)

def step (s : State) : State := (s.1+8,s.2.1/3,grow s.1 (s.2.1/3) s.2.2)

def run (h d a : ℕ) := step^[d] (initial h (3^d*a))

theorem spec (h d : ℕ) {a : ℕ} (ha : 0 < a) :
    (run h d a).1 = (Prefix.build h d a ha).P.T ∧ (run h d a).2.1 = a ∧
    Prints (item (Prefix.build h d a ha).P) (run h d a).2.2 := by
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

end Front

def front (h d a : ℕ) : List Item := (Front.run h d a).2.2

theorem front_spec (h d : ℕ) {a : ℕ} (ha : 0 < a) :
    Prints (item (Prefix.build h d a ha).P) (front h d a) :=
  (Front.spec h d ha).2.2

end DSA.Hardness.Wire
