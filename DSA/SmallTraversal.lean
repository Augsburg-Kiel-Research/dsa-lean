/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallCallNode

@[expose] public section

/-!
# Size of the traversal and correctness of assignment

Each processed request covers the cost of a marked call and its gap
dispatch. The root traversal therefore needs at most 4n+1 visits.
-/
namespace DSA.Machine.Boxing.Fine
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box.Fine (Ledger)
namespace Walk
open Box.Fine (jobs names)

open Box.Fine (Node turn Branch gaps Output run)

variable {ι : Type} (X : Instance ι) (tag : ι ↪ ℕ) {b s : ℕ}
    {P Q : Ledger ι} {ms : List ℚ} {xs : List ι}

theorem gap_children (hm : ms ≠ []) (i : ι) (ys : List ι) :
    let zs := i::ys
    let p := fun j => decide (Box.key ms (X.start j) = Box.key ms (X.start i))
    children (ms,core X tag b s P Q zs) =
      [([],core X tag b s P Q (zs.filter p)),
       (ms,core X tag b s P Q (zs.filter fun j => !p j))] := by
  have hn := List.isEmpty_eq_false_iff.mpr hm
  simp only [children,core,List.map_cons,List.isEmpty_cons,hn,Bool.false_eq_true,
    ↓reduceIte,dispatch]
  simp only [← List.map_cons,List.filter_map,Function.comp_def]
  rfl

theorem gap_empty (hm : ms ≠ []) (xs : List ι) :
    work (ms,core X tag b s P Q xs) = ([],[]) := by simp [work,hm]

variable {solve : List ι → Output ι}

theorem gap_traversal (hm : ms ≠ [])
    (hsolve : ∀ (k : List ℚ) (ys : List ι), ys ≠ [] → ys.Sublist xs →
      (∀ i ∈ ys, Box.key ms (X.start i) = k) →
        Trace ([],core X tag b s P Q ys) (4*ys.length - 2) (answer X tag (solve ys))) :
    Trace (ms,core X tag b s P Q xs) (4*xs.length+1)
      (answer X tag (gaps X ms solve xs.length xs)) := by
  suffices ∀ n (ys : List ι), ys.length ≤ n → ys.Sublist xs →
      Trace (ms,core X tag b s P Q ys) (4*ys.length+1)
        (answer X tag (gaps X ms solve n ys)) from
    this xs.length xs le_rfl (List.Sublist.refl _)
  have leaf (n : ℕ) : Trace (ms,core X tag b s P Q []) 1
        (answer X tag (gaps X ms solve n [])) := by
    have hg : gaps X ms solve n [] = ([],[]) := by cases n <;> rfl
    rw [hg]
    have h := Trace.leaf (q := (ms,core X tag b s P Q [])) rfl (le_refl 1)
    rw [gap_empty X tag hm] at h
    exact h
  intro n
  induction n with
  | zero =>
    intro ys h _
    have he : ys = [] := by simpa using h
    rw [he]
    exact leaf _
  | succ n ih =>
    intro ys hlen hsub
    cases ys with
    | nil => exact leaf _
    | cons j ys =>
      let k := Box.key ms (X.start j)
      let p : ι → Bool := fun i => decide (Box.key ms (X.start i) = k)
      let yes := (j::ys).filter p
      let no := (j::ys).filter (fun i => !p i)
      have hj : j ∈ yes := List.mem_filter.mpr ⟨List.mem_cons_self ..,by simp [p,k]⟩
      have hy := hsolve k yes (List.ne_nil_of_mem hj)
        (List.filter_sublist.trans hsub) (fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2)
      have hp : (yes ++ no).Perm (j::ys) := List.filter_append_perm p _
      have hs := hp.length_eq
      rw [List.length_append] at hs
      have hypos := List.length_pos_of_mem hj
      have hn := ih no (by omega) (List.filter_sublist.trans hsub)
      rw [gaps]
      dsimp only
      rw [answer_append]
      exact Trace.two (gap_children X tag hm _ _) (gap_empty X tag hm _) hy hn (by omega)

variable [DecidableEq ι]

theorem traversal (hb : 0 < b) (hs : 0 < s) (n : ℕ)
    (hlen : xs.length ≤ n) (hx : xs ≠ []) (h : Node X b s P Q xs) :
    Trace ([],core X tag b s P Q xs) (4*xs.length-2)
      (answer X tag (run X b s n P Q xs)) := by
  induction n generalizing xs P Q with
  | zero => exact (hx (by simpa using hlen)).elim
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons j ys =>
      let w := turn X b s P Q j ys
      have hw : Branch X b s P Q (j::ys) w := Box.Fine.turn_spec hb hs h
      obtain ⟨hne,he,hc⟩ := node X tag hb hs h
      have hr : Trace (w.2.1,core X tag b s Q (P++w.1.1) w.2.2)
          (4*w.2.2.length+1) (answer X tag
            (gaps X w.2.1 (run X b s n Q (P++w.1.1)) w.2.2.length w.2.2)) := by
        apply gap_traversal X tag hne
        intro k zs hn hy hk
        exact ih (Nat.le_of_lt_succ (hy.length_le.trans_lt (hw.smaller.trans_le hlen)))
          hn (hw.child k zs hy hk)
      rw [run]
      dsimp only
      rw [answer_append,← he]
      exact Trace.one hc hr (by have := hw.smaller; omega)

def assign (p : StripInput) : Answer :=
  if p.2.isEmpty then ([],[]) else execute ([],p.1,([],[]),p.2)

theorem assign_time : ComputableInPolyTime assign
    (encProd configCode (encList itemCode)) resultCode := by
  have hp := id' (encIn := encProd configCode (encList itemCode))
  exact ((listIsEmpty (encA := itemCode)).comp hp.snd').ite (const ([],[]))
    (execute_time.comp ((const []).prod (hp.fst'.prod ((const ([],[])).prod hp.snd'))))

theorem assign_spec (hb : 0 < b) (hs : 0 < s) (hn : xs.Nodup) :
    assign ((b,s),xs.map (item X tag)) = answer X tag (Box.Fine.assign X b s xs) := by
  by_cases hx : xs = []
  · subst xs
    rfl
  have hh := traversal X tag hb hs xs.length le_rfl hx (Box.Fine.root X b s hn)
  rw [assign]
  simp only [List.isEmpty_map,List.isEmpty_eq_false_iff.mpr hx,Bool.false_eq_true,↓reduceIte]
  exact hh.execute_eq (by simp [count,core]; omega)

end Walk
end DSA.Machine.Boxing.Fine
