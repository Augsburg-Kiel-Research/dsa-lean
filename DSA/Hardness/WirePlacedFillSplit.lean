/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WirePlacedFill

@[expose] public section

/-!
# Splitting the original jobs and filling the remaining cells

The two orders of operations produce identical lists, including
multiplicities. A placement found on the split jobs therefore gives
the ordered advice for the filled input after appending the fillers.
-/

namespace DSA.Hardness.Wire

private theorem mass_parts (c t : ℕ) (j : Job) :
    mass ((List.range (multiplicity c j)).map (fun _ => part c j)) t =
      if j.1 ≤ t ∧ t < j.2.1 then j.2.2 else 0 := by
  by_cases h : j.2.2 ≤ c <;> by_cases ht : j.1 ≤ t ∧ t < j.2.1 <;>
    simp [mass,multiplicity,part,h,ht,List.sum_replicate]

theorem mass_pieces (c : ℕ) (s : List Job) (t : ℕ) : mass (pieces c s) t = mass s t := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    have add (l r : List Job) : mass (l ++ r) t = mass l t + mass r t := by
      simp [mass]
    change mass (((List.range (multiplicity c j)).map (fun _ => part c j)) ++ pieces c s) t = _
    rw [add,mass_parts,ih]
    simp [mass]

private theorem pieces_unit (c : ℕ) (l : List (ℕ × ℕ)) :
    pieces c (l.map (fun x => (x.1,x.1+1,1))) = l.map (fun x => (x.1,x.1+1,1)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons]
    change pieces c ([(i.1,i.1+1,1)] ++ _) = _
    rw [pieces_append,ih]
    simp [pieces,multiplicity,part]

theorem pieces_fill (c K N : ℕ) (s : List Job) :
    pieces c (fill K N s) = fill K N (pieces c s) := by
  simp only [fill,pieces_append,pieces_unit,mass_pieces]

theorem fillPlaced_split_fst (K N c : ℕ) {s : List Job} {u : List (Job × ℕ)}
    (h : u.map Prod.fst = pieces c s) :
    (fillPlaced K N u).map Prod.fst = pieces c (fill K N s) := by
  rw [fillPlaced_fst,h,pieces_fill]

variable {J : Type} [Fintype J] {P : Prefix J} {K c : ℕ} {u : List (Job × ℕ)}
    {y : P.Parts c → ℕ}

private def unfilled (P : Prefix J) (c K : ℕ) :
    P.Parts c ⊕ (P.splitAt c).Extra K → (P.fill K).Parts c
  | .inl ⟨j,k⟩ => ⟨.inl j,k⟩
  | .inr ⟨t,i⟩ =>
    let e : P.Extra K := ⟨t,⟨i.val,by rw [← P.split_extra c]; exact i.isLt⟩⟩
    have pos : 0 < (P.fill K).copies c (.inr e) := by
      unfold Prefix.copies
      split <;> exact Nat.zero_lt_one
    ⟨.inr e,⟨0,pos⟩⟩

private def fillLabels (P : Prefix J) (c K : ℕ) :
    (P.fill K).Parts c ≃ P.Parts c ⊕ (P.splitAt c).Extra K where
  toFun := P.fillOwner c K
  invFun := unfilled P c K
  left_inv := by
    rintro ⟨(i|e),k⟩ <;> apply P.fillOwner_injective c K <;> rfl
  right_inv := by rintro (⟨j,k⟩|⟨t,i⟩) <;> rfl

theorem Prints.fillPlaced_split
    (h : Prints (fun j => (job (P.splitAt c) j,y j)) u)
    (hp : (P.splitAt c).Packed y K) :
    Prints (fun i => (job ((P.fill K).splitAt c) i,P.fillCells c K le_rfl hp i))
      (Wire.fillPlaced K (P.T+1) u) := by
  let e := fillLabels P c K
  refine (h.fillPlaced hp).equiv e.symm ?_
  intro i
  obtain ⟨i,rfl⟩ := e.surjective i
  rw [e.symm_apply_apply]
  obtain ⟨(j|j),k⟩ := i
  · rfl
  · refine Prod.ext ?_ rfl
    change (j.1.val,j.1.val+1,1) =
      (j.1.val,j.1.val+1,(P.fill K).partHeight c (.inr j))
    unfold Prefix.partHeight
    split <;> rfl

theorem fillPlaced_split_correct
    (h : Prints (fun j => (job (P.splitAt c) j,y j)) u)
    (hp : (P.splitAt c).Packed y K) :
    ∃ z, ((P.fill K).splitAt c).Packed z K ∧
      Prints (fun i => (job ((P.fill K).splitAt c) i,z i)) (fillPlaced K (P.T+1) u) :=
  ⟨_,P.fillCells_packed c K le_rfl hp,h.fillPlaced_split hp⟩

end DSA.Hardness.Wire
