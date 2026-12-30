/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Wire

@[expose] public section

namespace DSA.Hardness.Wire

variable {J I : Type} {P : Prefix J} {S : Prefix I} {s : List Item} {t : List Job}

def extendBlue (h w : ℕ) (u : Item) : Job :=
  (u.1,if u.2.1 = h+1 ∧ u.2.2.2 = false then h+1+w+1 else u.2.1,u.2.2.1)

def shift (h : ℕ) (u : Job) : Job :=
  (h+1+u.1,h+1+u.2.1,u.2.2)

def join (h w : ℕ) (s : List Item) (t : List Job) : List Job :=
  s.map (extendBlue h w) ++ t.map (shift h)

theorem prints_join (h : Prints (item P) s) (k : Prints (job S) t) :
    Prints (job (P.splice S)) (join P.T S.T s t) := by
  refine ((h.map (extendBlue P.T S.T)).append (k.map (shift P.T))).congr ?_
  rintro (j|i)
  · simp [job,extendBlue,item,Prefix.splice,Prefix.Blue]
    split
    · exact ite_eq_left (by assumption)
    · exact ite_eq_right (by assumption)
  · rfl

end DSA.Hardness.Wire
