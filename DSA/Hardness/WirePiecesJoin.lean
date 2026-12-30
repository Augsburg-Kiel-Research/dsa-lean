/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WirePieces
public import DSA.Hardness.SplitTestPlace

@[expose] public section

/-!
# Joining a placed prefix and a placed split suffix

The prefix addresses specify whole jobs. Extend the lifetimes of the
blue jobs that persist into the suffix and then split the prefix in
place. The new suffix addresses are supplied directly for each piece.
-/

namespace DSA.Hardness.Wire

def joinPlaced (h w c : ℕ) (u : List (Item × ℕ)) (v : List (Job × ℕ)) :
    List (Job × ℕ) :=
  piecesAt c (u.map (fun x => (extendBlue h w x.1,x.2))) ++
    v.map (fun x => (shift h x.1,x.2))

theorem joinPlaced_fst (h w c : ℕ) {u : List (Item × ℕ)} {v : List (Job × ℕ)}
    {front : List Item} {s : List Job} (hu : u.map Prod.fst = front)
    (hv : v.map Prod.fst = pieces c s) :
    (joinPlaced h w c u v).map Prod.fst = pieces c (join h w front s) := by
  rw [joinPlaced,List.map_append,piecesAt_fst,pieces_join,← hu,← hv]
  simp only [List.map_map,Function.comp_def]

variable {J I : Type} {P : Prefix J} {S : Prefix I} {c : ℕ}

private def joinParts (P : Prefix J) (S : Prefix I) (c : ℕ) :
    P.Parts c ⊕ S.Parts c ≃ (P.splice S).Parts c where
  toFun
    | .inl ⟨j,k⟩ => ⟨.inl j,k⟩
    | .inr ⟨i,k⟩ => ⟨.inr i,k⟩
  invFun
    | ⟨.inl j,k⟩ => .inl ⟨j,k⟩
    | ⟨.inr i,k⟩ => .inr ⟨i,k⟩
  left_inv := by rintro (⟨j,k⟩|⟨i,k⟩) <;> rfl
  right_inv := by rintro ⟨(j|i),k⟩ <;> rfl

theorem prints_joinPlaced {u : List (Item × ℕ)} {v : List (Job × ℕ)}
    {y : J → ℕ} {z : S.Parts c → ℕ}
    (h : Prints (fun j => (item P j,y j)) u)
    (k : Prints (fun j => (job (S.splitAt c) j,z j)) v) :
    Prints (fun i => (job ((P.splice S).splitAt c) i,P.spliceCells S c (Sum.elim y z) i))
      (joinPlaced P.T S.T c u v) := by
  have front := h.map (fun x => (extendBlue P.T S.T x.1,x.2))
  have split := front.indexed (fun x => multiplicity c x.1)
    (fun x i => (part c x.1,x.2+i))
  have right := k.map (fun x => (shift P.T x.1,x.2))
  refine (split.append right).equiv (joinParts P S c) ?_
  rintro (⟨j,t⟩|⟨i,t⟩)
  · change (part c (extendBlue P.T S.T (item P j)),y j+t.val) =
      (job ((P.splice S).splitAt c) ⟨.inl j,t⟩,y j+t.val)
    simp [part,extendBlue,item,job,Prefix.splitAt,Prefix.partHeight,Prefix.splice,Prefix.Blue]
    constructor <;> rfl
  · rfl

end DSA.Hardness.Wire
