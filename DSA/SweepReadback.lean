/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepMenuCost
public import DSA.BoxMachineColor
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup

@[expose] public section

/-!
# Reading a complete assignment in input order

Each witness contains full records in reverse arrival order. Reindexing
by the original labels also puts the members of each cell into the order
expected by the local packing algorithm.
-/
namespace DSA.Machine.SweepTape

open DSA.Parameters DSA.Parameters.Trial DSA.Address
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def byIndex (n : ℕ) (w : Witness) : Witness :=
  (List.range n).map fun i => ((w.map fun e => (e.1.1,e)).lookup i).getD default

def solutions (p : InputRows) : Table :=
  (run (compile ((p.1,(build p).1),(build p).2))).map (byIndex p.2.2.length)

def group (w : Witness) (d : ℕ) : List Boxing.Item :=
  (w.filter fun e => decide (e.2.2.2.2.2 = d)).map fun e => (e.1.2,e.1.1)

theorem byIndex_time : ComputableInPolyTime (fun p : ℕ × Witness => byIndex p.1 p.2)
    (encProd encUnary witnessCode) witnessCode := by
  have he : ComputableInPolyTime (fun e : Entry => (e.1.1,e))
      entryCode (encProd encUnary entryCode) := by fun_prop
  unfold byIndex
  apply mapWithInput (range.comp (fst _ _))
  exact (listLookup_with ((ComputableInPolyTime.map he).comp (fst _ _).snd')
    (snd _ _)).optionGetDWithInput (const default)

theorem solutions_time : ComputableInPolyTime solutions inputRowsCode tableCode :=
  mapWith byIndex_time ((length_list rowCode).comp (snd _ _).snd') (run_time.comp
    (compile_time.comp (((fst _ _).prod build_time.fst').prod build_time.snd')))

theorem group_time : ComputableInPolyTime (fun p : Witness × ℕ => group p.1 p.2)
    (encProd witnessCode encUnary) (encList Boxing.itemCode) := by
  have he : ComputableInPolyTime (fun e : Entry => (e.1.2,e.1.1)) entryCode Boxing.itemCode :=
    (fst _ _).snd'.prod (fst _ _).fst'
  have hf : ComputableInPolyTime (fun p : ℕ × Entry => decide (p.2.2.2.2.2.2 = p.1))
      (encProd encUnary entryCode) encBool := by fun_prop
  exact (ComputableInPolyTime.map he).comp (filterWith hf (snd _ _) (fst _ _))

variable {n m : ℕ} {ε : ℚ}
    (Z : Instance (Fin n)) (G : Sweep.Layout (Fin n) m) (cap : ℕ) (x : Fin n → ℕ)

theorem lookup_index {β : Type} {is : List (Fin n)} (f : Fin n → β)
    {i : Fin n} (hi : i ∈ is) :
    (is.map fun j => (j.val, f j)).lookup i.val = some (f i) := by
  induction is with
  | nil => simp at hi
  | cons j is ih =>
    rw [List.map_cons,List.lookup_cons]
    by_cases h : i = j
    · simp [h]
    · simpa [beq_eq_false_iff_ne.mpr (mt Fin.ext h)] using ih ((List.mem_cons.mp hi).resolve_left h)

theorem byIndex_witness :
    byIndex n (witness Z G cap (Z.arrivals (List.finRange n)).reverse x) =
      witness Z G cap (List.finRange n) x := by
  rw [byIndex,range_eq,List.map_map,witness,witness,List.map_map]
  apply List.map_congr_left
  intro i hi
  exact congrArg (fun o => Option.getD o default)
    (lookup_index (fun j => entry Z G cap j (x j)) (List.mem_reverse.mpr (Z.mem_arrivals.mpr hi)))

theorem solutions_eq (hε : 0 < ε)
    (hl : ∀ t, (Z.live t).card ≤ activeBound (Sweep.D ε)) :
    solutions (Padding.pad searchExponent (Rounding.accuracy ε),Sweep.D ε,rows Z) =
      ((plan hε Z).map
        (witness Z (layout (degree_large hε) Z) (Address.cap (Sweep.D ε)) (List.finRange n))).toList := by
  rw [solutions,build_eq (degree_large hε) (allowance hε) Z]
  change (run (compile (raw Z (layout (degree_large hε) Z) (Address.cap (Sweep.D ε))
    (Padding.pad searchExponent (Rounding.accuracy ε)) (List.finRange n)))).map
    (byIndex (rows Z).length) = _
  rw [compile_eq,run_eq Z _ _ (List.nodup_finRange _) hl (allowance_table hε),
    final_table,plan,show (rows Z).length = n by simp [rows]]
  cases Sweep.assign Z _ _ _ with
  | none => rfl
  | some x => simp [byIndex_witness]

theorem dest_eq (d : Fin m) (o : Option (Fin m)) : dest o = d.val+1 ↔ o = some d := by
  cases o <;> simp [dest,Fin.val_inj]

theorem group_witness (d : Fin m) :
    group (witness Z G cap (List.finRange n) x) (d.val+1) =
      (G.members x d).sort.map (Boxing.item Z Fin.valEmbedding) := by
  rw [group,witness,List.filter_map,List.map_map]
  have he :
      (List.finRange n).filter (fun i => decide (dest (G.choice i (x i)).dest = d.val+1)) =
      (G.members x d).sort := by
    refine List.SortedLT.eq_of_mem_iff ?_ (Finset.sortedLT_sort _) ?_
    · exact List.sortedLT_iff_pairwise.mpr ((List.sortedLT_iff_pairwise.mp
        (List.sortedLT_finRange n)).filter _)
    · intro i
      simp [dest_eq]
  rw [← he]
  rfl

theorem lookup_bounds (d : Fin m) :
    (bounds G).lookup (d.val+1) = some (G.budget d) := by
  suffices ∀ (ds : List (Fin m)), d ∈ ds →
      (ds.map (limit G)).lookup (d.val+1) = some (G.budget d) from this _ (List.mem_finRange _)
  intro ds hd
  induction ds with
  | nil => simp at hd
  | cons e ds ih =>
    rw [List.map_cons,limit,List.lookup_cons]
    by_cases h : d = e
    · simp [h]
    · have h' : d.val+1 ≠ e.val+1 := fun hh => h (Fin.ext (Nat.succ.inj hh))
      simpa [beq_eq_false_iff_ne.mpr h'] using ih ((List.mem_cons.mp hd).resolve_left h)

end DSA.Machine.SweepTape
