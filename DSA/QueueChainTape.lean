/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueCover
public import DSA.BoxMachineUnit

@[expose] public section

/-!
# Computing a chain partition on binary tapes

Both folds store at most N chains on N initial records. Each chain is
strictly nested, hence has distinct members even on malformed inputs.
-/

namespace DSA.Queue
open Machine Machine.Boxing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev chainCode := encList itemCode
abbrev tableCode := encList chainCode
abbrev workCode := encProd chainCode tableCode

theorem best_time : ComputableInPolyTime best tableCode chainCode := by
  apply listHeadDWithInput _ (const [])
  refine mergeSortWithInput (r := fun (_ : Table) (i j : Chain) => j.length ≤ i.length)
    id' ?_ (fun _ _ _ _ h h' => h'.trans h) (fun _ _ _ => le_total _ _)
  unfold encCapturedComparison
  exact unary_le.comp (((length itemCode).comp (snd _ _)).prod ((length itemCode).comp (fst _ _).snd'))

theorem inside_time : ComputableInPolyTime (fun p : Item × Chain => inside p.1 p.2)
    (encProd itemCode chainCode) encBool := by
  have ht : ComputableInPolyTime (fun p : Item × Item => decide (Nested p.1 p.2))
      (encProd itemCode itemCode) encBool := by
    unfold Nested itemCode rowCode
    fun_prop
  exact allWith ht (fst _ _) (snd _ _)

theorem inner_time : ComputableInPolyTime (fun p : Item × Table => inner p.1 p.2)
    (encProd itemCode tableCode) chainCode :=
  best_time.comp (filterWith inside_time (fst _ _) (snd _ _))

theorem extend_time : ComputableInPolyTime (fun p : Table × Item => extend p.1 p.2)
    (encProd tableCode itemCode) tableCode := by
  have ht := fst tableCode itemCode
  have hi := snd tableCode itemCode
  exact (cons chainCode).comp (((cons itemCode).comp
    (hi.prod (inner_time.comp (hi.prod ht)))).prod ht)

def chainSize (xs : Chain) := (chainCode xs).length
def rowBudget (xs : Chain) := chainSize xs * (2*chainSize xs+1)
def tableBudget (xs : Chain) := chainSize xs * (2*rowBudget xs+1)

theorem row_poly : PolyBounded chainSize rowBudget := by
  have h : PolyBounded chainSize chainSize := PolyBounded.self
  exact h.mul (((PolyBounded.const 2).mul h).add (PolyBounded.const 1))

theorem table_poly : PolyBounded chainSize tableBudget := by
  have h : PolyBounded chainSize chainSize := PolyBounded.self
  exact h.mul (((PolyBounded.const 2).mul row_poly).add (PolyBounded.const 1))

theorem row_cost {xs c : Chain} (hl : c.length ≤ xs.length) (hc : c ⊆ xs) :
    (chainCode c).length ≤ rowBudget xs :=
  length_encList_le_mul itemCode (hl.trans (Cslib.Encoding.length_le_length_encList _ _))
    (fun _ hi => length_le_encList_of_mem _ (hc hi))

theorem table_cost {xs : Chain} {ts : Table} (hl : ts.length ≤ xs.length) (hv : Valid xs ts) :
    (tableCode ts).length ≤ tableBudget xs := by
  apply length_encList_le_mul chainCode (hl.trans (Cslib.Encoding.length_le_length_encList _ _))
  intro c hc
  obtain ⟨hg,hs⟩ := hv _ hc
  exact row_cost (hg.nodup.length_le_of_subset hs) hs

theorem paths_time : ComputableInPolyTime paths chainCode tableCode := by
  have he (xs : Chain) : paths xs = (sorted xs).foldl extend [] := by simp [paths,table]
  rw [funext he]
  let inv := fun (xs done : Chain) (ts : Table) => ts.length = done.length ∧ Valid xs ts
  refine (foldl_spec (step := extend) sorted_time (const []) extend_time inv
    (by intro; simp [inv,Valid]) ?_ table_poly ?_).1
  · intro xs done ts i hp h
    have hi : i ∈ xs := by
      have hh := hp.subset (show i ∈ done ++ [i] by simp)
      simpa [sorted] using hh
    refine ⟨by simp [extend,h.1],?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hm
    · obtain ⟨hg,hs,hh⟩ := h.2.inner_spec i
      exact ⟨List.pairwise_cons.mpr ⟨hh,hg⟩,List.cons_subset.mpr ⟨hi,hs⟩⟩
    exact h.2 _ hm
  · intro xs done ts hp h
    exact table_cost (h.1.le.trans (by simpa [sorted] using hp.length_le)) h.2

theorem longest_time : ComputableInPolyTime longest chainCode chainCode := best_time.comp paths_time

theorem rank_time : ComputableInPolyTime (fun p : Chain × Item => rank p.1 p.2)
    (encProd chainCode itemCode) encUnary := by
  have hx := fst chainCode itemCode
  have hi := snd chainCode itemCode
  have hu := inner_time.comp (hi.prod (paths_time.comp hx))
  exact ((length itemCode).comp hu).of_enc_eq fun _ => rfl

theorem rest_time : ComputableInPolyTime rest chainCode chainCode := by
  have h : ComputableInPolyTime (fun p : Chain × Item => !decide (p.2 ∈ p.1))
      (encProd chainCode itemCode) encBool :=
    bool_not.comp (decide_mem (fst _ _) (snd _ _))
  exact filterWith h longest_time id'

def step (v : Chain × Table) (_ : Item) := (rest v.1,longest v.1 :: v.2)

theorem step_time : ComputableInPolyTime (fun p : (Chain × Table) × Item => step p.1 p.2)
    (encProd workCode itemCode) workCode := by
  have hp := fst workCode itemCode
  exact (rest_time.comp hp.fst').prod ((cons chainCode).comp
    ((longest_time.comp hp.fst').prod hp.snd'))

theorem run_eq (ys xs : Chain) (ts : Table) :
    (ys.foldl step (xs,ts)).2.reverse = ts.reverse ++ peel ys.length xs := by
  induction ys generalizing xs ts with
  | nil => simp [peel]
  | cons i ys ih =>
    rw [List.foldl_cons,step,ih]
    simp [peel]

theorem chains_time : ComputableInPolyTime chains chainCode tableCode := by
  have he (xs : Chain) : chains xs = (xs.foldl step (xs,[])).2.reverse := by simp [run_eq,chains]
  rw [funext he]
  let inv := fun (xs done : Chain) (v : Chain × Table) =>
    v.1.Sublist xs ∧ v.2.length = done.length ∧ Valid xs v.2
  have hb := (((PolyBounded.const 2).mul row_poly).add (PolyBounded.const 1)).add table_poly
  apply (listReverse _).comp
  suffices hh : ComputableInPolyTime (fun xs => xs.foldl step (xs,[])) chainCode workCode from hh.snd'
  refine (foldl_spec (step := step) id' (id'.prod (const [])) step_time inv
    (by intro; simp [inv,Valid]) ?_ hb ?_).1
  · intro xs done v i hp h
    refine ⟨(rest_sub _).trans h.1,by simp [step,h.2.1],?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hm
    · exact ⟨(longest_spec v.1).1,(longest_spec v.1).2.1.trans h.1.subset⟩
    exact h.2.2 _ hm
  · intro xs done v hp h
    rw [length_encProd]
    exact Nat.add_le_add (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (row_cost h.1.length_le h.1.subset)) _)
      (table_cost (h.2.1.le.trans hp.length_le) h.2.2)

end DSA.Queue
