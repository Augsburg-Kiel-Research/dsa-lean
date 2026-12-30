/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveSlotTree
public import DSA.ReserveFixedRows

/-!
# Lifetime consistency for the trial

Before a request's own rank, all its slots lie in one child at each
step. At its rank the decisions may differ between children but agree
in the home row. Later ranks cannot change any cell on the envelope
and cannot initiate another transfer of this request.
-/

@[expose] public section

namespace DSA.Parameters.Trial

open Finset Reserve Time

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {y : ι → ℚ} {q : Ranked ι} {s t : ℚ}

theorem split_route (T : Trial X D H) (y : ι → ℚ) (z : Coins ι D) (s : ℚ)
    {d : ℕ} (hd : d < stages D) :
    ∃ fs, T.route y z s =
      ((List.range d).map fun i => T.frame y z i s) ++ T.frame y z d s :: fs ∧
        ∀ f ∈ fs, d < f.depth ∧ s ∈ f.times := by
  let k := stages D - (d+1)
  have he : stages D = d+1+k := by unfold k; omega
  refine ⟨(List.range k).map (fun i => T.frame y z (d+1+i) s),?_,?_⟩
  · rw [route,he,List.range_add,List.range_succ,List.map_append,List.map_append,
      List.append_assoc,List.map_map]
    rfl
  · intro f hf
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
    exact ⟨Nat.lt_of_succ_le (Nat.le_add_right _ _),T.in_copy _ s⟩

namespace Witness

variable (h : T.Witness y) (z : Coins ι D)

theorem final_step (hs : q ∈ T.rankedAt T.root s) (ht : q ∈ T.rankedAt T.root t)
    (hr : ¬T.straddles y q.label) (hp : ¬crosses h q)
    (x : T.Atom y) (hx : x ∈ T.strip y q.label) :
    (T.frame y z q.depth s).stops ((T.mesh y).rowId x) =
      (T.frame y z q.depth t).stops ((T.mesh y).rowId x) := by
  rw [h.row_atom hr hx]
  exact frame_home z hs ht hp le_rfl

theorem lifetime (hs : q ∈ T.rankedAt T.root s) (ht : q ∈ T.rankedAt T.root t)
    (hr : ¬T.straddles y q.label) (hp : ¬crosses h q)
    (a : T.State y) (keep : Ranked ι → Bool) (L : Balance D) :
    T.Agrees y q.label (T.lastState y a (T.route y z s)) (T.lastState y a (T.route y z t)) ∧
    T.survivors y a keep (T.route y z s) q = T.survivors y a keep (T.route y z t) q ∧
    ∀ c, h.weightAt a keep (T.route y z s) L q c = h.weightAt a keep (T.route y z t) L q c := by
  have hd := (ranked_valid hs).1.1
  obtain ⟨fs,es,ls⟩ := split_route T y z s hd
  obtain ⟨gs,et,lt⟩ := split_route T y z t hd
  have he : ((List.range q.depth).map fun i => T.frame y z i s) =
      ((List.range q.depth).map fun i => T.frame y z i t) :=
    List.map_congr_left fun _ hi => frame_earlier z hs ht (List.mem_range.mp hi)
  rw [es,et,he]
  generalize (List.range q.depth).map (fun i => T.frame y z i t) = pre
  induction pre generalizing a keep L with
  | nil =>
    simp only [List.nil_append,lastState,survivors,weightAt]
    have eq := h.final_step z hs ht hr hp
    have hc := claim_local q.depth a eq
    refine ⟨?_,?_,?_⟩
    · intro x hx
      exact (later_agrees _ hs ls x hx).trans
        ((congrArg Status.index (advance_local q.depth a (eq x hx))).trans
          (later_agrees _ ht lt x hx).symm)
    · rw [later_remain _ _ (fun g hg => (ls g hg).1),
        later_remain _ _ (fun g hg => (lt g hg).1)]
      simp only [remain,send,frame] at hc ⊢
      rw [hc]
      rfl
    · intro c
      rw [h.later_zero _ _ (fun g hg => (ls g hg).1),
        h.later_zero _ _ (fun g hg => (lt g hg).1)]
      simp only [send,frame] at hc ⊢
      rw [hc]
      rfl
  | cons f pre ih =>
    simp only [List.cons_append,lastState,survivors,weightAt]
    obtain ⟨ha,hk,hv⟩ := ih (T.advance y f.depth f.stops a) (T.remain y f a keep)
      (Reserve.advance (Scales.error (base D)) L (h.bill a keep f))
    exact ⟨ha,hk,fun c => congrArg (_ + ·) (hv c)⟩

theorem same_home (hs : q ∈ T.rankedAt T.root s) (ht : q ∈ T.rankedAt T.root t)
    (hr : ¬T.straddles y q.label) (hp : ¬crosses h q) (a : T.State y) {v : Address.Choice D}
    (hv : T.AtHome y (T.lastState y a (T.route y z s)) q.label v) :
    T.AtHome y (T.lastState y a (T.route y z t)) q.label v :=
  h.stable (h.lifetime z hs ht hr hp a (fun _ => true) (fun _ _ => 0)).1 hv

theorem same_fraction (hs : q ∈ T.rankedAt T.root s) (ht : q ∈ T.rankedAt T.root t)
    (hr : ¬T.straddles y q.label) (hp : ¬crosses h q)
    (first : Fin D) (a : T.State y) (keep : Ranked ι → Bool) :
    h.fraction first a keep (T.route y z s) q = h.fraction first a keep (T.route y z t) q :=
  funext (h.lifetime z hs ht hr hp a keep (seed first (Scales.error (base D)))).2.2

end Witness
end DSA.Parameters.Trial
