/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepTape

@[expose] public section

/-!
# The polynomial tape bound of the padded sweep

At most the indicated number of witnesses survives a step. Each has
one record per arrival processed so far, each copied from the original
list of candidates. These bounds apply to arbitrary padded records,
including ones which do not describe an instance.
-/
namespace DSA.Machine.SweepTape
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def SizeInv (x : Input) (done : List Event) (ss : Table) : Prop :=
  ss.length ≤ x.1.1 + 1 ∧ ∀ w ∈ ss, w.length = done.length ∧
    ∀ e ∈ w, ∃ v ∈ x.2, e ∈ v.1

theorem size_initial (x : Input) : SizeInv x [] [[]] := by simp [SizeInv]

theorem size_step (x : Input) (done : List Event) (ss : Table) (v : Event)
    (hp : done ++ [v] <+: x.2) (hs : SizeInv x done ss) :
    SizeInv x (done ++ [v]) (step x.1 ss v) := by
  refine ⟨by simp [step],?_⟩
  intro w hw
  have hm := (Sweep.merge_sublist _ _).subset ((List.take_sublist _ _).subset hw)
  obtain ⟨u,hu,hw⟩ := List.mem_flatMap.mp hm
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hw).1
  obtain ⟨hl,hh⟩ := hs.2 u hu
  refine ⟨by simp [hl],?_⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨v,hp.subset (by simp),he⟩
  · exact hh _ ha

def bits (x : Input) := (inputCode x).length

theorem bound_credits (x : Input) : x.1.1 ≤ bits x := by
  have h := (length_le_encProd_left encUnary (encList boundCode) x.1).trans
    (length_le_encProd_left limitsCode (encList eventCode) x)
  simpa only [bits,inputCode,encUnary_apply,List.length_replicate] using h

theorem bound_events (x : Input) : x.2.length ≤ bits x :=
  (Cslib.Encoding.length_le_length_encList eventCode x.2).trans
    (length_le_encProd_right limitsCode (encList eventCode) x)

theorem bound_entry (x : Input) {v : Event} (hv : v ∈ x.2) {e : Entry} (he : e ∈ v.1) :
    (entryCode e).length ≤ bits x :=
  (SizedListEncoding.length_elem_le (encL := witnessCode) _ _ he).trans
    ((length_le_encProd_left witnessCode (encList itemCode) v).trans
      ((SizedListEncoding.length_elem_le (encL := encList eventCode) _ _ hv).trans
        (length_le_encProd_right limitsCode (encList eventCode) x)))

def workspace (x : Input) := (bits x+1) * (2*(bits x*(2*bits x+1))+1)

theorem bound_workspace (x : Input) (done : List Event) (ss : Table)
    (hp : done <+: x.2) (hs : SizeInv x done ss) :
    (tableCode ss).length ≤ workspace x := by
  apply length_encList_le_mul witnessCode (hs.1.trans (Nat.succ_le_succ (bound_credits x)))
  intro w hw
  obtain ⟨hl,he⟩ := hs.2 w hw
  apply length_encList_le_mul entryCode (hl.le.trans (hp.length_le.trans (bound_events x)))
  intro e hm
  obtain ⟨v,hv,he⟩ := he _ hm
  exact bound_entry x hv he

theorem workspace_poly : PolyBounded bits workspace := by
  have h : PolyBounded bits bits :=
    (show ComputableInPolyTime id inputCode inputCode from id').polyBounded_length
  exact (h.add (.const 1)).mul (((PolyBounded.const 2).mul
    (h.mul (((PolyBounded.const 2).mul h).add (.const 1)))).add (.const 1))

theorem run_time : ComputableInPolyTime run inputCode tableCode :=
  (foldlWith_spec (step := step) (init := fun _ => [[]]) (fst _ _) (snd _ _) (const _)
    step_time SizeInv size_initial size_step workspace_poly bound_workspace).1

end DSA.Machine.SweepTape
