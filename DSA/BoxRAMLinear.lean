/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMUnitSpec
public import DSA.BoxRAMChunks

@[expose] public section
namespace DSA.RAM.UnitHeap
open Box Box.Fast
variable {n a b s k i j d W : ℕ} {xs ys zs : List ℕ} {gs ps : List (List ℕ)} {X : Instance ℕ}

def ordinary (gs : List (List ℕ)) : Located ℕ :=
  gs.map fun g => bundle g g.idxOf

def ordCode (a : ℕ) (gs : List (List ℕ)) := unitCode a (ordinary gs)

def linear (a b : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | j, i::is => i::(a+j/b)::(j%b)::linear a b (j+1) is

theorem linear_length (a b j : ℕ) (xs : List ℕ) : (linear a b j xs).length = 3*xs.length := by
  induction xs generalizing j with
  | nil => rfl
  | cons i xs ih => simp [linear,ih,Nat.mul_succ]

theorem linear_append (a b j : ℕ) (xs ys : List ℕ) :
    linear a b j (xs++ys) = linear a b j xs ++ linear a b (j+xs.length) ys := by
  induction xs generalizing j with
  | nil => simp [linear]
  | cons i xs ih =>
    simp [linear,ih,show j+1+xs.length = j+(xs.length+1) by omega]

theorem linear_shift (hb : 0 < b) (a i : ℕ) (xs : List ℕ) :
    linear a b (i+b) xs = linear (a+1) b i xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [linear,linear,Nat.add_div_right _ hb,Nat.add_mod_right,
      show a+(i/b+1) = a+1+i/b by omega,show i+b+1 = i+1+b by omega,ih]

theorem linear_prefix (a : ℕ) (h : i+xs.length ≤ b)
    (hy : ∀ j (hj : j < xs.length), ys.idxOf xs[j] = i+j) :
    linear a b i xs = xs.flatMap fun x => [x,a,ys.idxOf x] := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at h
    have hh : ys.idxOf x = i := by
      have hh := hy 0 (by simp)
      exact hh
    rw [linear,Nat.div_eq_of_lt (by omega : i < b),Nat.mod_eq_of_lt (by omega : i < b),
      List.flatMap_cons,hh,add_zero,ih (by omega)]
    · rfl
    · intro j hj
      rw [show i+1+j = i+(j+1) by omega]
      exact hy (j+1) (by simpa using hj)

theorem linear_eq (hb : 0 < b) (h : Regular b gs) (hd : gs.flatten.Nodup) (a : ℕ) :
    linear a b 0 gs.flatten = ordCode a gs := by
  induction gs generalizing a with
  | nil => rfl
  | cons g gs ih =>
    rw [Regular] at h
    rw [List.flatten_cons,List.nodup_append] at hd
    have hp : linear a b 0 g = g.flatMap fun x => [x,a,g.idxOf x] :=
      linear_prefix a (by omega) fun j hj => by simpa using hd.1.idxOf_getElem j hj
    have ht : linear a b g.length gs.flatten = ordCode (a+1) gs := by
      by_cases he : gs = []
      · subst gs; rfl
      · rw [h.2.2.1 he,← ih h.2.2.2 hd.2.1]
        simpa using linear_shift hb a 0 gs.flatten
    rw [List.flatten_cons,linear_append,hp,zero_add,ht]
    simp [ordCode,ordinary,bundle,unitCode,List.flatMap_map]

theorem unitCode_append (d : ℕ) (x y : Located ℕ) :
    unitCode d (x++y) = unitCode d x ++ unitCode (d+x.length) y := by
  induction x generalizing d with
  | nil => simp [unitCode]
  | cons g x ih =>
    simp [unitCode,ih,show d+1+x.length = d+(x.length+1) by omega]

theorem ordCode_append (a : ℕ) (gs ps : List (List ℕ)) :
    ordCode a (gs++ps) = ordCode a gs ++ ordCode (a+gs.length) ps := by
  simp [ordCode,ordinary,unitCode_append]

theorem ordCode_length (a : ℕ) (gs : List (List ℕ)) :
    (ordCode a gs).length = 3*gs.flatten.length := by
  induction gs generalizing a with
  | nil => rfl
  | cons g gs ih =>
    simp [ordCode,ordinary,bundle,unitCode,List.flatMap_map] at ih ⊢
    rw [ih,mul_add,mul_comm g.length]

end DSA.RAM.UnitHeap
