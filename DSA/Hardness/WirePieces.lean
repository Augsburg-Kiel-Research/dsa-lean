/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireSplice
public import DSA.Hardness.SplitTestParts
public import DSA.Hardness.BisectFormulaParts

@[expose] public section

/-!
# Printing split requests in their original order

For each job, enumerate its pieces by increasing part index before
proceeding to the next job. A supplied bottom address is increased by
the part index when subdividing in place. In the bisection variant
all heights are expressed in half-units.
-/

namespace DSA.Hardness.Wire

theorem Prints.indexed {J α β : Type} {s : List α} {f : J → α}
    (h : Prints f s) (n : α → ℕ) (g : α → ℕ → β) :
    Prints (fun i : Σ j, Fin (n (f j)) => g (f i.1) i.2.val)
      (s.flatMap fun x => (List.range (n x)).map (g x)) := by
  obtain ⟨l,d,m,rfl⟩ := h
  refine ⟨l.sigma (fun j => List.finRange (n (f j))),
    d.sigma (fun _ => List.nodup_finRange _), ?_, ?_⟩
  · rintro ⟨j,i⟩
    exact List.mem_sigma.mpr ⟨m j,List.mem_finRange _⟩
  · rw [List.sigma,List.map_flatMap,List.flatMap_map]
    congr 1
    funext j
    have e : (List.finRange (n (f j))).map Fin.val = List.range (n (f j)) := by simp
    rw [← e,List.map_map,List.map_map]
    rfl

def multiplicity (c : ℕ) (j : Job) := if j.2.2 ≤ c then j.2.2 else 1

def part (c : ℕ) (j : Job) : Job :=
  (j.1,j.2.1,if j.2.2 ≤ c then 1 else j.2.2)

def pieces (c : ℕ) (s : List Job) : List Job :=
  s.flatMap fun j => (List.range (multiplicity c j)).map (fun _ => part c j)

def piecesAt (c : ℕ) (s : List (Job × ℕ)) : List (Job × ℕ) :=
  s.flatMap fun x => (List.range (multiplicity c x.1)).map (fun k => (part c x.1,x.2+k))

def halves (c : ℕ) (s : List Job) : List Job :=
  s.flatMap fun j => (List.range (if j.2.2 ≤ c then 2 else 1)).map
    (fun _ => (j.1,j.2.1,if j.2.2 ≤ c then j.2.2 else 2*j.2.2))

theorem piecesAt_fst (c : ℕ) (s : List (Job × ℕ)) :
    (piecesAt c s).map Prod.fst = pieces c (s.map Prod.fst) := by
  simp [piecesAt,pieces,List.map_flatMap,List.flatMap_map,Function.comp_def]

theorem pieces_append (c : ℕ) (s t : List Job) :
    pieces c (s ++ t) = pieces c s ++ pieces c t :=
  List.flatMap_append

theorem piecesAt_append (c : ℕ) (s t : List (Job × ℕ)) :
    piecesAt c (s ++ t) = piecesAt c s ++ piecesAt c t :=
  List.flatMap_append

theorem halves_append (c : ℕ) (s t : List Job) :
    halves c (s ++ t) = halves c s ++ halves c t :=
  List.flatMap_append

theorem pieces_shift (c h : ℕ) (s : List Job) :
    pieces c (s.map (shift h)) = (pieces c s).map (shift h) := by
  rw [pieces,pieces,List.flatMap_map,List.map_flatMap]
  congr 1
  funext j
  rw [List.map_map]
  rfl

theorem piecesAt_shift (c h : ℕ) (s : List (Job × ℕ)) :
    piecesAt c (s.map (fun x => (shift h x.1,x.2))) =
      (piecesAt c s).map (fun x => (shift h x.1,x.2)) := by
  simp [piecesAt,List.flatMap_map,List.map_flatMap,Function.comp_def,part,multiplicity,shift]

theorem halves_shift (c h : ℕ) (s : List Job) :
    halves c (s.map (shift h)) = (halves c s).map (shift h) := by
  rw [halves,halves,List.flatMap_map,List.map_flatMap]
  congr 1
  funext j
  rw [List.map_map]
  rfl

theorem pieces_join (c h w : ℕ) (s : List Item) (t : List Job) :
    pieces c (join h w s t) =
      pieces c (s.map (extendBlue h w)) ++ (pieces c t).map (shift h) := by
  rw [join,pieces_append,pieces_shift]

theorem halves_join (c h w : ℕ) (s : List Item) (t : List Job) :
    halves c (join h w s t) =
      halves c (s.map (extendBlue h w)) ++ (halves c t).map (shift h) := by
  rw [join,halves_append,halves_shift]

variable {J : Type} {P : Prefix J} {y : J → ℕ} {s : List Job} {u : List (Job × ℕ)}

theorem Prints.pieces (h : Prints (job P) s) (c : ℕ) :
    Prints (job (P.splitAt c)) (Wire.pieces c s) :=
  h.indexed (multiplicity c) (fun j _ => part c j)

theorem Prints.piecesAt (h : Prints (fun j => (job P j,y j)) u) (c : ℕ) :
    Prints (fun i => (job (P.splitAt c) i,y i.1+i.2.val)) (Wire.piecesAt c u) :=
  h.indexed (fun x => multiplicity c x.1) (fun x k => (part c x.1,x.2+k))

theorem Prints.halves (h : Prints (job P) s) (c : ℕ) :
    Prints (job (P.halfUnits c)) (Wire.halves c s) :=
  h.indexed (fun j => if j.2.2 ≤ c then 2 else 1)
    (fun j _ => (j.1,j.2.1,if j.2.2 ≤ c then j.2.2 else 2*j.2.2))

end DSA.Hardness.Wire
