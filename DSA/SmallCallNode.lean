/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallTrace

@[expose] public section

/-!
# Exact simulation of a marked call

The inherited ledger has only as many entries as hit jobs. Its two
components are labels from the old ledgers or from the current input.
-/
namespace DSA.Machine.Boxing.Fine
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box.Fine (Ledger)
namespace Walk
open Box.Fine (jobs names)

open Box.Fine (Node turn Branch)
open Box.Algorithm (markers markers_eq)

variable {ι : Type} (X : Instance ι) (tag : ι ↪ ℕ) {b s : ℕ}
    {P Q : Ledger ι} {j : ι} {ys : List ι} [DecidableEq ι]

theorem inherited_eq {xs : List ι} {w : Box.Fine.Fork ι} {p : Core}
    (hw : Branch X b s P Q xs w)
    (hi : items p = (jobs (P++Q) ++ xs).map (item X tag))
    (hr : raw p = encLedger X tag w.1.1)
    (hl : (hit p).length + w.2.2.length = xs.length) :
    inherited p = encLedger X tag w.1.1 := by
  obtain ⟨yes,hyes,hpart⟩ := hw.part
  have hsub (i : ι) (hi : i ∈ jobs w.1.1) : i ∈ xs :=
    hpart.mem_iff.mp (List.mem_append_left _ (hyes.residual_mem hi))
  have hs : (encLedger X tag w.1.1).length ≤ (hit p).length := by
    have h₁ := hyes.perm.length_eq
    have h₂ := hpart.length_eq
    simp only [Box.Fine.data,jobs,List.length_map,List.length_append,encLedger] at h₁ h₂ ⊢
    omega
  rw [inherited,hr,List.take_of_length_le hs,hi]
  apply List.filter_eq_self.mpr
  intro r hr
  obtain ⟨⟨i,z⟩,hz,rfl⟩ := List.mem_map.mp hr
  have hin := hsub i (Box.Fine.pair_job hz)
  have hn := hw.ready.named z
    (by
      rw [Box.Fine.names_add,Box.Fine.names_add]
      exact List.mem_append_right _ (List.mem_append_right _ (Box.Fine.pair_name hz)))
  simp only [Box.Fine.jobs_add,List.mem_append] at hn
  have hzn : z ∈ jobs (P++Q) ++ xs := by
    simp only [Box.Fine.jobs_add,List.mem_append]
    rcases hn with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (hsub z h)
  simp only [keep,Prod.map_fst,Prod.map_snd,Outer.is_item]
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (List.mem_append_right _ hin),decide_eq_true hzn⟩

theorem node (hb : 0 < b) (hs : 0 < s) (h : Node X b s P Q (j::ys)) :
    let w := turn X b s P Q j ys
    let p := core X tag b s P Q (j::ys)
    w.2.1 ≠ [] ∧ work ([],p) = answer X tag w.1 ∧
      children ([],p) = [(w.2.1,core X tag b s Q (P++w.1.1) w.2.2)] := by
  let xs := j :: ys
  let p := core X tag b s P Q xs
  let w := turn X b s P Q j ys
  let A := (jobs (P++Q)).toFinset
  let ms := markers X A xs (X.start j)
  let yes := xs.filter (Box.hits X ms)
  let no := xs.filter fun i => !Box.hits X ms i
  let d := Box.levels (b*s*s)
  let free := Box.Fine.vacant b (Box.Fine.live X (X.start j) P)
  have he : marks p = ms := by
    unfold marks p xs
    rw [project_core,Outer.marks_core]
  have hms : ms = Box.marks X (Box.Algorithm.support X xs) A (X.start j) := markers_eq _ _ _ _
  have hm : ms.length < 2 ^ d := by
    rw [hms]
    exact (Box.marks_length (X.start j) h.changes).trans_lt
      (Box.marks_fit (Nat.mul_pos (Nat.mul_pos hb hs) hs))
  have hne : ms ≠ [] := by
    rw [hms]
    exact List.ne_nil_of_mem (Box.marks_progress _ _ _ _)
  have hh : split (marks p) (xs.map (item X tag)) =
      (yes.map (item X tag),no.map (item X tag)) := by
    rw [he,split_eq X tag]
  have hy : hit p = yes.map (item X tag) := congrArg Prod.fst hh
  have hn : unhit p = no.map (item X tag) := congrArg Prod.snd hh
  have hr : raw p = encLedger X tag w.1.1 := by
    have hv : slots p = free.map (item X tag) := slots_core X tag _ _ _ _ _ _
    rw [raw,he,hy,hv]
    exact MedianPass.execute_spec X tag s hb d hm yes free
  have ho : Outer.median (project p) = represent X tag (Box.balanced X b s d ms yes) := by
    change Median.execute ((b,s),marks p,hit p) = _
    rw [he,hy]
    exact Median.execute_spec X tag s hb d hm yes
  have hl : (hit p).length + w.2.2.length = xs.length := by
    rw [hy,List.length_map,← List.length_append]
    exact (List.filter_append_perm (Box.hits X ms) xs).length_eq
  have hg : inherited p = encLedger X tag w.1.1 :=
    inherited_eq X tag (Box.Fine.turn_spec hb hs h) (items_core X tag _ _ _ _ _) hr hl
  change ms ≠ [] ∧ work ([],p) = answer X tag w.1 ∧
    children ([],p) = [(ms,core X tag b s Q (P++w.1.1) no)]
  refine ⟨hne,?_,?_⟩
  · change (raw p,(Outer.median (project p)).2) = _
    rw [hr,ho]
    rfl
  · have hp : p.2.2.isEmpty = false := rfl
    simp only [children,hp,List.isEmpty_nil,Bool.false_eq_true,↓reduceIte,branch,he,hg,hn]
    simp only [core,encLedger_append]
    rfl

end Walk
end DSA.Machine.Boxing.Fine
