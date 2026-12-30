/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepReadback

@[expose] public section

/-!
# Translating local packing offsets inside shared cells

A fixed reservation needs only its lower endpoint. For a shared cell we
gather its members, run the local procedure with the cell's budget, and
translate the offset by the cell's lower endpoint. The implementation
can repeat the local procedure for each object without affecting the
polynomial dependence on the padded input.
-/
namespace DSA.Machine.SweepTape

open DSA.Parameters DSA.Parameters.Trial DSA.Address
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev LocalData := (ℚ × ℚ) × List Boxing.Item
abbrev LocalSolver := LocalData → List Bound
abbrev LocalState := ℚ × List Bound × Witness
abbrev localCode := encProd (encProd encRat encRat) (encList Boxing.itemCode)
abbrev stateCode := encProd encRat (encProd (encList boundCode) witnessCode)

def LocalSpec (f : LocalSolver) : Prop :=
  ∀ {n : ℕ} (Z : Instance (Fin n)) (a C : ℚ) (xs : List (Fin n)),
    0 < a → a ≤ 1 → 0 ≤ C → xs.Nodup →
    (∀ i ∈ xs, Z.height i ≤ Box.rho a*C) →
    ∀ i ∈ xs, (f ((a,C),xs.map (Boxing.item Z Fin.valEmbedding))).lookup i.val =
      some (Box.Algorithm.pack Z a C xs i)

def placeEntry (f : LocalSolver) (q : LocalState) (e : Entry) : ℚ :=
  let d := e.2.2.2.2.2
  let C := (q.2.1.lookup d).getD 0
  let offsets := f ((q.1,C),group q.2.2 d)
  e.2.2.2.1 + (if d = 0 then 0 else (offsets.lookup e.1.1).getD 0)

def packRows (f : LocalSolver) (p : InputRows) : List (List ℚ) :=
  (solutions p).map fun w => w.map (placeEntry f (error p.2.1,(build p).1,w))

variable {f : LocalSolver}

theorem placeEntry_time (hf : ComputableInPolyTime f localCode (encList boundCode)) :
    ComputableInPolyTime (fun p : LocalState × Entry => placeEntry f p.1 p.2)
      (encProd stateCode entryCode) encRat := by
  have hd : ComputableInPolyTime (fun p : LocalState × Entry => p.2.2.2.2.2.2)
      (encProd stateCode entryCode) encUnary := by fun_prop
  have hc := (listLookup_with (fst stateCode entryCode).snd'.fst' hd).optionGetDWithInput (const 0)
  have ho := hf.comp (((fst _ _).fst'.prod hc).prod
    (group_time.comp ((fst _ _).snd'.snd'.prod hd)))
  have hb := (listLookup_with ho (snd _ _).fst'.fst').optionGetDWithInput (const 0)
  exact rat_add' (snd _ _).snd'.snd'.snd'.fst'
    (ite_decide (decide_eq' hd (const 0)) (const 0) hb)

theorem packRows_time (hf : ComputableInPolyTime f localCode (encList boundCode)) :
    ComputableInPolyTime (packRows f) inputRowsCode (encList outputCode) := by
  unfold packRows
  apply mapWithInput solutions_time
  exact mapWith (placeEntry_time hf) ((error_time (fst _ _).snd'.fst').prod
    ((build_time.comp (fst _ _)).fst'.prod (snd _ _))) (snd _ _)

variable {n m c : ℕ} {a ε : ℚ} {Z : Instance (Fin n)} {G : Sweep.Layout (Fin n) m}
    {x : Fin n → ℕ}

theorem placeEntry_spec (hf : LocalSpec f) (ha : 0 < a) (h1 : a ≤ 1)
    (hs : ∀ i d, (G.choice i (x i)).dest = some d → Z.height i ≤ Box.rho a * G.budget d)
    (i : Fin n) :
    placeEntry f (a,bounds G,witness Z G c (List.finRange n) x) (entry Z G c i (x i)) =
      G.bottom x (G.offsets x (Box.Algorithm.smallPack Z a)) i := by
  cases hi : (G.choice i (x i)).dest with
  | none => simp [placeEntry,entry,item,Sweep.Layout.bottom,hi,dest]
  | some d =>
    have hm : i ∈ (G.members x d).sort := (Finset.mem_sort _).mpr (G.mem_members.mpr hi)
    have h := hf Z a (G.budget d) (G.members x d).sort ha h1 (G.budget_nonneg _)
      (Finset.sort_nodup _ _) (fun j hj => hs _ _ (G.mem_members.mp ((Finset.mem_sort _).mp hj))) i hm
    simp only [placeEntry,entry,item,Sweep.Layout.bottom,hi,dest,Nat.succ_ne_zero,ite_false,lookup_bounds,Option.getD_some,
      group_witness,h]
    rfl

theorem packRows_spec (hf : LocalSpec f) (hε : 0 < ε)
    (hl : ∀ t, (Z.live t).card ≤ activeBound (Sweep.D ε)) :
    let G := layout (degree_large hε) Z
    let a := error (Sweep.D ε)
    packRows f (Padding.pad searchExponent (Rounding.accuracy ε),Sweep.D ε,rows Z) =
      ((plan hε Z).map (fun x =>
        List.ofFn (G.bottom x (G.offsets x (Box.Algorithm.smallPack Z a))))).toList := by
  dsimp only
  rw [packRows,solutions_eq Z hε hl,build_eq (degree_large hε) (allowance hε) Z]
  cases hx : plan hε Z with
  | none => rfl
  | some x =>
    let G := layout (degree_large hε) Z
    have hh := (G.feasible_iff_admissible Z (cap (Sweep.D ε)) x (List.nodup_finRange _)
      List.mem_finRange).mp (Sweep.assign_sound Z _ _ hx)
    have ha := error_pos (degree_large hε)
    have h1 : error (Sweep.D ε) ≤ 1 := (error_le (degree_large hε)).trans
      ((Sweep.theta_le hε).1.trans (by norm_num))
    have hs (i : Fin n) (d) (hd : (G.choice i (x i)).dest = some d) :
        Z.height i ≤ Box.rho (error (Sweep.D ε))*G.budget d :=
      layout_small (degree_large hε) Z i (x i) d (hh.legal i).2 hd
    simp only [Option.map_some,Option.toList_some,List.map_cons,List.map_nil,List.ofFn_eq_map,
      List.cons.injEq,and_true]
    rw [show (witness Z G (cap (Sweep.D ε)) (List.finRange n) x) =
      (List.finRange n).map (fun i => entry Z G (cap (Sweep.D ε)) i (x i)) from rfl]
    rw [List.map_map]
    exact List.map_congr_left (fun i _ => placeEntry_spec hf ha h1 hs i)

end DSA.Machine.SweepTape
