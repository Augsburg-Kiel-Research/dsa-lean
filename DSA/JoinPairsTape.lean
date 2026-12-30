/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinMatchFolds
public import DSA.JoinMatchRelabel
public import DSA.BoxMachineMedian

@[expose] public section

/-!
# Pairing consecutive vertices

Compute the two matchings by unary positions on two equal lists,
then reconstruct the ordered vertex sequence by contraction. The
first and second endpoint orders need only be permutations of
one another with even length.
-/

namespace DSA.Join.Matchings.Code
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {α β : Type}

def pairs : List α → Pairs α
  | [] => []
  | [_] => []
  | a::b::xs => (a,b)::pairs xs

theorem pairs_spec (xs : List α) (he : xs.length % 2 = 0) : vertices (pairs xs) = xs := by
  match xs with
  | [] => rfl
  | [a] => simp at he
  | a::b::xs =>
    rw [pairs,vertices_cons,pairs_spec xs (by simp only [List.length_cons] at he; omega)]

theorem pairs_map (f : α ↪ β) (xs : List α) :
    pairs (xs.map f) = (pairs xs).map (edgeMap f) := by
  match xs with
  | [] => rfl
  | [a] => rfl
  | a::b::xs =>
    rw [List.map_cons,List.map_cons,pairs,pairs_map f xs,pairs]; rfl

theorem pairs_eq (d : α) (xs : List α) :
    pairs xs = (List.range (xs.length / 2)).map fun i =>
      (xs.getD (2*i) d,xs.getD (2*i+1) d) := by
  match xs with
  | [] => simp [pairs]
  | [a] => simp [pairs]
  | a::b::xs =>
    rw [pairs,pairs_eq d xs,show (a::b::xs).length/2=xs.length/2+1 by simp; omega,
      List.range_succ_eq_map,List.map_cons,List.map_map]
    congr 1

variable (enc : α ↪ List Bool)

theorem pairs_time (d : α) : ComputableInPolyTime pairs (encList enc) (pairsCode enc) := by
  rw [funext (pairs_eq d)]
  have hi := snd (encList enc) encUnary
  have hn := unary_mul' (const 2) hi
  have hh := fst (encList enc) encUnary
  have he := (listGetDWithInput hh hn d).prod (listGetDWithInput hh (unary_succ.comp hn) d)
  exact mapWith he id' (range.comp (unary_div' (length enc) (const 2)))

theorem vertices_time : ComputableInPolyTime vertices (pairsCode enc) (encList enc) := by
  have hp := id' (encIn := edgeCode enc)
  have hc := cons enc
  have he := hc.comp (hp.fst'.prod (hc.comp (hp.snd'.prod (const []))))
  exact flatMapWith (he.comp (snd encBool _)) (const false) id'

variable [DecidableEq α]

def weave (xs ys : List α) := contract (pairs xs) (pairs ys)

theorem weave_spec {xs ys : List α} (hp : xs.Perm ys) (he : xs.length%2=0) :
    (vertices (weave xs ys)).Perm xs ∧
      (∀ t, Ascending t xs → inner t (weave xs ys) ≤ 1) ∧
      (∀ t, Ascending t ys → outer t (weave xs ys) false ≤ 3) := by
  have hl := pairs_spec xs he
  have hr := pairs_spec ys (hp.length_eq ▸ he)
  have hh : (vertices (pairs xs)).Perm (vertices (pairs ys)) := by rwa [hl,hr]
  obtain ⟨hs,hf⟩ := contract_spec hh
  refine ⟨by simpa only [hl,weave] using hs.perm.symm,fun t ht => ?_,fun t ht => hf.2 t (by rwa [hr])⟩
  rw [weave,← hs.inner_eq t]
  exact inner_one (by rwa [hl])

theorem weave_map [DecidableEq β] (f : α ↪ β) (xs ys : List α) :
    vertices (weave (xs.map f) (ys.map f)) = (vertices (weave xs ys)).map f := by
  rw [weave,pairs_map,pairs_map,contract_map,vertices_map]; rfl

theorem weave_time (d : α) : ComputableInPolyTime
    (fun p : List α × List α => vertices (weave p.1 p.2))
    (encProd (encList enc) (encList enc)) (encList enc) :=
  (vertices_time enc).comp ((contract_time enc).comp
    (((pairs_time enc d).comp (fst _ _)).prod ((pairs_time enc d).comp (snd _ _))))

end DSA.Join.Matchings.Code
