/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RankRAMScatter
public import DSA.RAMEndpointOrder

@[expose] public section

/-!
# Relating the rank stream to Scatter.input and to endpoint ranks
-/
namespace DSA.RAM.Sorting.Ranks
open Block Network Finset
open scoped DSA.RAM.Block
variable {N n i j L : ℕ} {x : Table} {v : Key} {I : Input} {s t : Store}

theorem input_eq {xs : List ℕ} (h : xs.length = n) :
    Scatter.input (records v n xs) = Scatter.source n (lookup xs) (amounts v n xs) := by
  rw [Scatter.input,records,List.length_map,h]
  unfold Scatter.source
  congr 1
  funext k
  have hh : k.val / 2 < xs.length := by omega
  have hi : k.val / 2 < (xs.map fun i => (i,rank v n i)).length := by simpa
  simp only [Scatter.loc,Scatter.field,List.getD_eq_getElem _ _ hi,List.getElem_map,
    lookup_eq hh,amounts,Function.comp_apply,rankZ]

/-- Every interleaved word agrees with the existing input convention
for scattering records. The record list is ordered by value. -/
theorem scan_records (hp : Packed I v N) (hs : Sorted v x N) (hn : n ≤ N)
    (h : Initial x N n s) :
    ∃ t ps, Exec I block s t (expense N (volume v x N)) ∧
      t.out.reverse.toArray = Scatter.input ps ∧
      ps.Perm ((List.range n).map fun i => (i,rank v n i)) ∧
      ordered v (ps.map Prod.fst) := by
  obtain ⟨t,he,ht,ha,hb⟩ := interleaved hp hs hn h
  refine ⟨t,records v n (labels x n N),he,?_,ha.map _,?_⟩
  · rw [input_eq (ha.length_eq.trans List.length_range)]
    exact ht
  · simpa [records,Function.comp_def] using hb

variable {α : Type} [Fintype α] {e : α ≃ Fin n} {key : α → ℚ}

theorem rank_near (hk : ∀ i : Fin n, v i.val = key (e.symm i)) (i : Fin n) :
    rank v n i.val = Near.rank key (e.symm i) := by
  rw [rank_count,Near.rank]
  symm
  apply card_bij (fun a _ => (e a).val)
  · intro a ha
    refine mem_filter.mpr ⟨mem_range.mpr (e a).isLt,?_⟩
    rw [hk,hk,e.symm_apply_apply]
    exact (mem_filter.mp ha).2
  · intro a _ b _ he
    exact e.injective (Fin.ext he)
  · intro j hj
    obtain ⟨hj,hlt⟩ := mem_filter.mp hj
    let k : Fin n := ⟨j,mem_range.mp hj⟩
    refine ⟨e.symm k,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [← hk,← hk]
      exact hlt
    · rw [e.apply_symm_apply]

theorem order_near (hk : ∀ i : Fin n, v i.val = key (e.symm i)) :
    (List.range n).map (rankZ v n) = List.ofFn fun i : Fin n => (Near.rank key (e.symm i):ℤ) := by
  apply List.ext_getElem
  · simp
  intro i hi _
  have hh : i < n := by simpa using hi
  simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn,rankZ]
  exact congrArg Nat.cast (rank_near hk ⟨i,hh⟩)

def endpoint (X : Instance (Fin n)) (i : ℕ) :=
  if h : i < n+n then Near.ends X (finSumFinEquiv.symm ⟨i,h⟩) else 0

def output (X : Instance (Fin n)) :=
  List.ofFn (fun i => (Near.left X i:ℤ)) ++ List.ofFn (fun i => (Near.right X i:ℤ))

theorem endpoint_order (X : Instance (Fin n))
    (hk : ∀ i : Fin (n+n), v i.val = Near.ends X (finSumFinEquiv.symm i)) :
    (List.range (n+n)).map (rankZ v (n+n)) = output X := by
  rw [order_near hk,List.ofFn_add]
  unfold output
  congr 1 <;> apply congrArg List.ofFn <;> funext i
  · have hh : finSumFinEquiv.symm (Fin.castLE (show n ≤ n+n by omega) i) =
        Sum.inl i := by
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply,finSumFinEquiv_apply_left]
      rfl
    simp [hh,Near.left]
  · have hh : finSumFinEquiv.symm (i.addNat n) = Sum.inr i := by
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply,finSumFinEquiv_apply_right]
      exact Fin.ext (Nat.add_comm _ _)
    simp [hh,Near.right]

theorem endpoints {b : Cmd} {c : ℕ} {X : Instance (Fin n)}
    (hk : ∀ i : Fin (n+n), v i.val = Near.ends X (finSumFinEquiv.symm i))
    (hp : Packed I v N) (hs : Sorted v x N) (hn : n+n ≤ N) (h : Initial x N (n+n) s)
    (hb : Exec I b {} s c) :
    let m := timeBound (b ▷ block) (c + expense N (volume v x N))
    let u := runFor (b ▷ block).program I m
    let z := routed (n+n) (result u).toArray
    u.status = .halted ∧ z.status = .halted ∧ result z = output X ∧
      u.time + z.time ≤ m + Scatter.routing (n+n) := by
  rw [← endpoint_order X hk]
  exact compose hp hs hn h hb

end DSA.RAM.Sorting.Ranks
