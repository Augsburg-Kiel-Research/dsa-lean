/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WirePlacedFillTime
public import DSA.Hardness.BisectFormulaMap

@[expose] public section

/-!
# Appending the two halves of each mandatory filler

For a positive cutoff, each unit filler occupies two half-unit cells.
The order of the half-unit enumeration agrees with the order obtained
by filling in original units and then bisecting every added job.
-/

namespace DSA.Hardness.Wire

private theorem mass_double (c t : ℕ) (j : Job) :
    mass (halves c [j]) t = 2*mass [j] t := by
  by_cases h : j.2.2 ≤ c <;> by_cases ht : j.1 ≤ t ∧ t < j.2.1 <;>
    simp [halves,mass,h,ht,two_mul]

theorem mass_halves (c : ℕ) (s : List Job) (t : ℕ) :
    mass (halves c s) t = 2*mass s t := by
  induction s with
  | nil => simp [halves,mass]
  | cons j s ih =>
    have add (l r : List Job) : mass (l ++ r) t = mass l t + mass r t := by
      simp [mass]
    change mass (halves c ([j] ++ s)) t = 2*mass ([j] ++ s) t
    rw [halves_append,add,add,mass_double,ih,Nat.mul_add]

private theorem filter_slot (K v : ℕ) :
    ((List.range K).filter (fun i => decide (i < K-v))) = List.range (K-v) := by
  apply (List.pairwise_lt_range.filter _).sortedLT.eq_of_mem_iff
    List.pairwise_lt_range.sortedLT
  intro i
  simp only [List.mem_filter,List.mem_range,decide_eq_true_eq]
  omega

private theorem fill_slots (K N : ℕ) (s : List Job) :
    fill K N s = s ++ (List.range N).flatMap
      (fun t => List.replicate (K-mass s t) (t,t+1,1)) := by
  simp only [fill,List.product,List.filter_flatMap,List.map_flatMap,List.filter_map,
    Function.comp_def,List.map_map,List.map_const',filter_slot,List.length_range]

private theorem halves_slot (c t v : ℕ) (hc : 1 ≤ c) :
    halves c (List.replicate v (t,t+1,1)) = List.replicate (2*v) (t,t+1,1) := by
  induction v with
  | zero => rfl
  | succ v ih =>
    rw [List.replicate_succ]
    change halves c ([(t,t+1,1)] ++ _) = _
    rw [halves_append,ih,Nat.mul_succ]
    simp [halves,hc,List.replicate_succ]

theorem halves_fill (c K N : ℕ) (s : List Job) (hc : 1 ≤ c) :
    halves c (fill K N s) = fill (2*K) N (halves c s) := by
  rw [fill_slots,fill_slots,halves_append]
  congr 1
  conv_lhs => unfold halves; rw [List.flatMap_assoc]
  congr 1
  funext t
  rw [mass_halves,← Nat.mul_sub]
  exact halves_slot c t _ hc

theorem fillPlaced_halves_fst (K N c : ℕ) {s : List Job} {u : List (Job × ℕ)}
    (h : u.map Prod.fst = halves c s) (hc : 1 ≤ c) :
    (fillPlaced (2*K) N u).map Prod.fst = halves c (fill K N s) := by
  rw [fillPlaced_fst,h,halves_fill c K N s hc]

variable {J : Type} [Fintype J] {P : Prefix J} {K c : ℕ} {u : List (Job × ℕ)}
    {y : P.Halves c → ℕ}

private def originalHalf (P : Prefix J) (c K : ℕ) (hc : 1 ≤ c) :
    P.Halves c ⊕ (P.halfUnits c).Extra (2*K) → (P.fill K).Halves c
  | .inl ⟨j,k⟩ => ⟨.inl j,k⟩
  | .inr ⟨t,i⟩ =>
    let e : P.Extra K := ⟨t,⟨i.val/2,by
      have hi := i.isLt.trans_eq (P.halfUnits_extra c K t.val)
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (hi.trans_eq (Nat.mul_comm _ _))⟩⟩
    ⟨.inr e,⟨i.val%2,by
      change i.val%2 < if 1 ≤ c then 2 else 1
      rw [ite_eq_left hc]
      exact Nat.mod_lt _ (by decide)⟩⟩

private theorem restoreHalf (P : Prefix J) (c K : ℕ) (hc : 1 ≤ c) :
    Function.RightInverse (originalHalf P c K hc) (P.asFiller c K) := by
  rintro (⟨j,k⟩|⟨t,i⟩)
  · rfl
  · have eq : (⟨2*(i.val/2)+i.val%2, by omega⟩ :
        Fin ((P.halfUnits c).extraCount (2*K) t.val)) = i := Fin.ext (by dsimp; omega)
    exact congrArg (fun k => (Sum.inr ⟨t,k⟩ : P.Halves c ⊕ (P.halfUnits c).Extra (2*K))) eq

private def halfLabels (P : Prefix J) (c K : ℕ) (hc : 1 ≤ c) :
    (P.fill K).Halves c ≃ P.Halves c ⊕ (P.halfUnits c).Extra (2*K) where
  toFun := P.asFiller c K
  invFun := originalHalf P c K hc
  left_inv i := P.asFiller_injective c K (restoreHalf P c K hc (P.asFiller c K i))
  right_inv := restoreHalf P c K hc

private theorem job_half (P : Prefix J) (c K : ℕ) (hc : 1 ≤ c)
    (i : (P.fill K).Halves c) :
    job ((P.halfUnits c).fill (2*K)) (P.asFiller c K i) =
      job ((P.fill K).halfUnits c) i := by
  obtain ⟨(j|e),k⟩ := i
  · rfl
  · refine Prod.ext rfl (Prod.ext rfl ?_)
    exact (ite_eq_left hc).symm

theorem Prints.fillPlaced_halves
    (h : Prints (fun j => (job (P.halfUnits c) j,y j)) u)
    (hp : (P.halfUnits c).Packed y (2*K)) (hc : 1 ≤ c) :
    Prints (fun i => (job ((P.fill K).halfUnits c) i,
      Sum.elim y ((P.halfUnits c).fillerCell (2*K) le_rfl hp) (P.asFiller c K i)))
      (Wire.fillPlaced (2*K) (P.T+1) u) := by
  let e := halfLabels P c K hc
  refine (h.fillPlaced hp).equiv e.symm ?_
  intro i
  obtain ⟨i,rfl⟩ := e.surjective i
  rw [e.symm_apply_apply]
  exact Prod.ext (job_half P c K hc i) rfl

theorem fillPlaced_halves_correct
    (h : Prints (fun j => (job (P.halfUnits c) j,y j)) u)
    (hp : (P.halfUnits c).Packed y (2*K)) (hc : 1 ≤ c) :
    ∃ z, ((P.fill K).halfUnits c).Packed z (2*K) ∧
      Prints (fun i => (job ((P.fill K).halfUnits c) i,z i)) (fillPlaced (2*K) (P.T+1) u) := by
  refine ⟨_,?_,h.fillPlaced_halves hp hc⟩
  have fit := (P.halfUnits c).fill_place (2*K) le_rfl hp
  refine fit.refine_cells _ (P.asFiller c K) (fun _ => 0) ?_ ?_ ?_ ?_
  · exact fun i => congrArg Prod.fst (job_half P c K hc i).symm
  · exact fun i => congrArg (fun x => x.2.1) (job_half P c K hc i).symm
  · intro i
    rw [Nat.zero_add]
    exact (congrArg (fun x => x.2.2) (job_half P c K hc i).symm).le
  · exact fun _ _ ne eq => (ne (P.asFiller_injective c K eq)).elim

theorem filledBottoms_halves_correct {s : List Job} (hu : u.map Prod.fst = halves c s)
    (h : Prints (fun j => (job (P.halfUnits c) j,y j)) u)
    (hp : (P.halfUnits c).Packed y (2*K)) (hc : 1 ≤ c) :
    let b := filledBottoms (2*K) (P.T+1) u
    let l := halves c (fill K (P.T+1) s)
    b.length = l.length ∧ ∃ z, ((P.fill K).halfUnits c).Packed z (2*K) ∧
      Prints (fun i => (job ((P.fill K).halfUnits c) i,z i)) (l.zip b) := by
  intro b l
  have eq : (fillPlaced (2*K) (P.T+1) u).map Prod.fst = l :=
    fillPlaced_halves_fst K (P.T+1) c hu hc
  have align : l.zip b = fillPlaced (2*K) (P.T+1) u := by
    rw [← eq,show b = (fillPlaced (2*K) (P.T+1) u).map Prod.snd from rfl]
    generalize fillPlaced (2*K) (P.T+1) u = r
    induction r with
    | nil => rfl
    | cons x r ih => simp [ih]
  rw [align]
  exact ⟨by rw [← eq]; simp [b,filledBottoms],fillPlaced_halves_correct h hp hc⟩

end DSA.Hardness.Wire
