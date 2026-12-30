/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireFill
public import DSA.Hardness.WirePieces
public import DSA.Hardness.SplitTestPlace

@[expose] public section

/-!
# Printing a packed list with unit fillers

At a slot, scan all candidate addresses from bottom to top and remove
those occupied by a live request. The filler of rank i uses the i-th
remaining address. The number of fillers depends only on the jobs, so
forgetting the addresses recovers the unplaced list in its exact order.
-/

namespace DSA.Hardness.Wire

def occupiedAt (u : List (Job × ℕ)) (t a : ℕ) : Bool :=
  u.any (fun x => decide (x.1.1 ≤ t ∧ t < x.1.2.1 ∧ x.2 ≤ a ∧ a < x.2+x.1.2.2))

def available (K t : ℕ) (u : List (Job × ℕ)) : List ℕ :=
  (List.range K).filter (fun a => !occupiedAt u t a)

def fillPlaced (K N : ℕ) (u : List (Job × ℕ)) : List (Job × ℕ) :=
  u ++ (((List.range N).product (List.range K)).filter
    (fun z => decide (z.2 < K - mass (u.map Prod.fst) z.1))).map
      (fun z => ((z.1,z.1+1,1),(available K z.1 u).getD z.2 0))

theorem fillPlaced_fst (K N : ℕ) (u : List (Job × ℕ)) :
    (fillPlaced K N u).map Prod.fst = fill K N (u.map Prod.fst) := by
  rw [fillPlaced,List.map_append,List.map_map]
  rfl

theorem available_sorted (K t : ℕ) (u : List (Job × ℕ)) :
    (available K t u).SortedLT :=
  (List.pairwise_lt_range.filter _).sortedLT

variable {J : Type} [Fintype J] {P : Prefix J} {y : J → ℕ} {u : List (Job × ℕ)} {K : ℕ}

theorem Prints.occupiedAt (h : Prints (fun j => (job P j,y j)) u) (t a : ℕ) :
    Wire.occupiedAt u t a = true ↔ a ∈ P.occupied y t := by
  obtain ⟨l,_,m,rfl⟩ := h
  simp [Wire.occupiedAt,List.any_eq_true,m,Prefix.mem_occupied,Prefix.Active,job,and_assoc]

theorem Prints.available (h : Prints (fun j => (job P j,y j)) u) (K t : ℕ) :
    Wire.available K t u = (P.vacant y K t).sort := by
  apply (available_sorted _ _ _).eq_of_mem_iff (Finset.sortedLT_sort _)
  intro a
  simp [Wire.available,Prefix.vacant,← h.occupiedAt]

theorem Prints.free_cell (h : Prints (fun j => (job P j,y j)) u)
    (hp : P.Packed y K) (e : P.Extra K) :
    (Wire.available K e.1.val u).getD e.2.val 0 = P.fillerCell K le_rfl hp e := by
  have lt : e.2.val < (P.vacant y K e.1.val).sort.length := by
    rw [Finset.length_sort]
    exact e.2.isLt.trans_le (P.vacant_count K le_rfl hp _)
  rw [h.available,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt,Option.getD_some,
    Prefix.fillerCell,Finset.orderEmbOfFin_apply]
  rfl

private def extraLabels (P : Prefix J) (K : ℕ) :
    {z : Fin (P.T+1) × Fin K // z.2.val < P.extraCount K z.1.val} ≃ P.Extra K where
  toFun z := ⟨z.val.1,z.val.2.val,z.property⟩
  invFun z := ⟨(z.1,⟨z.2.val,z.2.isLt.trans_le (Nat.sub_le _ _)⟩),z.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem Prints.fillPlaced (h : Prints (fun j => (job P j,y j)) u) (hp : P.Packed y K) :
    Prints (fun i => (job (P.fill K) i,Sum.elim y (P.fillerCell K le_rfl hp) i))
      (Wire.fillPlaced K (P.T+1) u) := by
  let keep := fun z : ℕ × ℕ => decide (z.2 < K - Wire.mass (u.map Prod.fst) z.1)
  let ok := fun z : Fin (P.T+1) × Fin K => z.2.val < P.extraCount K z.1.val
  have old : Prints (job P) (u.map Prod.fst) := h.map Prod.fst
  have grid := (Prints.range (P.T+1)).product (Prints.range K)
  have good := grid.select keep ok (fun z => by simp [keep,ok,old.mass,Prefix.extraCount])
  let put := fun z : ℕ × ℕ => ((z.1,z.1+1,1),(Wire.available K z.1 u).getD z.2 0)
  have extra : Prints (fun j : P.Extra K =>
      ((j.1.val,j.1.val+1,1),P.fillerCell K le_rfl hp j))
      ((((List.range (P.T+1)).product (List.range K)).filter keep).map put) :=
    (good.map put).equiv (extraLabels P K) (fun j =>
      Prod.ext rfl (h.free_cell hp (extraLabels P K j)))
  refine (h.append extra).congr ?_
  rintro (j|j) <;> rfl

theorem fillPlaced_correct (h : Prints (fun j => (job P j,y j)) u) (hp : P.Packed y K) :
    ∃ z, (P.fill K).Packed z K ∧
      Prints (fun i => (job (P.fill K) i,z i)) (fillPlaced K (P.T+1) u) :=
  ⟨_,P.fill_place K le_rfl hp,h.fillPlaced hp⟩

end DSA.Hardness.Wire
