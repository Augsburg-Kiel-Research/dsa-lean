/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallColumnTime
public import DSA.SmallCarry

@[expose] public section

/-!
# Exact simulation of the dyadic carry

The length clip is inactive on every valid column, including the last
step of arbitrary arity.
-/
namespace DSA.Machine.Boxing.Fine
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box.Fine (Ledger)
open DSA.Box
open Algorithm (Trays Good join sing level depth level_le blank)
open Layers (Cells labels labels_time tag_exists labels_eq encode State Digits value valueFrom value_cons
  chosen record record_time select_eq owner_eq hue hue_eq hue_le container container_spec unique_group
  chosen_spec flatten_eq mem_eq Model stateCode)

open Layers (problem problem_depth addNew)

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {tag : ι ↪ ℕ}
    {p k n b M : ℕ} {h u : ℚ} {i : ι} {us xs ys now later : List ι}
    {v : Trays ι} {z : State}

theorem tick_spec (hp : 0 < p) (hu0 : 0 < u) (hb : 0 < b)
    (hb' : (if n = 0 then k else 2) = b)
    (hn : us.Nodup) (hs : ((ys ++ now) ++ later).Perm us)
    (hd : M+1 ≤ depth X h us + 1)
    (ha : now = us.filter (fun j => decide (level h (X.height j) = n)))
    (hw : ∀ j ∈ now, Box.Fine.Near p (u/2^n) (X.height j))
    (hg : Good X ((u/2^n)) ys v)
    (hm : Model X tag i ((u/2^n)) v us.length M z) :
    let w := Box.Fine.lift X ((u/2^n)) b (accuracy p n) (join v (sing now))
    Good X (b * (u/2^n)) (ys ++ now) w ∧
    Model X tag i (2 * (u/2^n)) w us.length (M+1)
      (tick (problem X tag p h k i us) z n) := by
  have hn' := (List.nodup_append.mp (hs.nodup_iff.mpr hn)).1
  have hl : (ys ++ now).length ≤ us.length := by
    simp only [← hs.length_eq,List.length_append]
    omega
  have hsub : ys ++ now ⊆ us := fun _ hj => hs.mem_iff.mp (List.mem_append_left _ hj)
  have hj := hg.join (Box.Fine.singles_spec hw).1 (List.Perm.refl _)
  have hu : 0 < u/2^n := by positivity
  have he := (Box.Fine.lift_spec hn' hj hu hb (accuracy_pos hp n)).1
  have ha' := (model_advance (hm.add hg hn') hj hn' hl hu hb (accuracy_pos hp n))
  have hs' := ha'.limit_le (p := p) (k := k) he hl hsub hd
  refine ⟨he,?_⟩
  have hi : injectBand (problem X tag p h k i us) z n =
      advance b (accuracy p n) (item X tag i) (addNew z (now.map (item X tag))) := by
    simp only [injectBand,problem,List.filter_map,hb',ha]
    rfl
  rw [tick]
  dsimp only
  rw [hi,ite_eq_left hs']
  exact ha'


theorem carryRun_spec (hp : 0 < p) (hu : 0 < u) (hk : 0 < k) (hn : us.Nodup)
    (hw : ∀ j ∈ us, Box.Fine.Near p (u/2^level h (X.height j)) (X.height j))
    (hs : (ys ++ xs).Perm us)
    (hd : M+n = depth X h us)
    (ha : xs = us.filter (fun j => decide (level h (X.height j) ≤ n)))
    (hg : Good X ((u/2^n)) ys v)
    (hm : Model X tag i ((u/2^n)) v us.length M z) :
    Model X tag i (2*(u/2^0)) (Box.Fine.carry X p h u k n xs v) us.length (depth X h us + 1)
      (carryRun (problem X tag p h k i us) z n) := by
  induction n generalizing xs ys M v z with
  | zero =>
    simp only [Nat.add_zero] at hd
    subst M
    have hc : xs = us.filter (fun j => decide (level h (X.height j) = 0)) := by
      simpa only [Nat.le_zero] using ha
    have hw' (j : ι) (hj : j ∈ xs) : Box.Fine.Near p (u/2^0) (X.height j) := by
      rw [hc] at hj
      obtain ⟨hj,he⟩ := List.mem_filter.mp hj
      rw [← of_decide_eq_true he]
      exact hw j hj
    have hs' : ((ys ++ xs) ++ []).Perm us := by simpa
    rw [Box.Fine.carry,carryRun,List.range_one,List.reverse_singleton,List.foldl_cons,List.foldl_nil]
    exact (tick_spec (n := 0) (M := depth X h us) hp hu hk (by simp) hn hs' le_rfl hc hw' hg hm).2
  | succ n ih =>
    let q := fun j => decide (level h (X.height j) = n+1)
    let now := xs.filter q
    let later := xs.filter (fun j => !q j)
    have hc : now = us.filter (fun j => decide (level h (X.height j) = n+1)) := by
      unfold now
      rw [ha,List.filter_filter]
      apply List.filter_congr
      intro j _
      simp [q]
      exact Eq.le
    have hl : later = us.filter (fun j => decide (level h (X.height j) ≤ n)) := by
      unfold later
      rw [ha,List.filter_filter]
      apply List.filter_congr
      intro j _
      apply Bool.eq_iff_iff.mpr
      simp only [q,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
      omega
    have hw' (j : ι) (hj : j ∈ now) : Box.Fine.Near p (u/2^(n+1)) (X.height j) := by
      rw [hc] at hj
      obtain ⟨hj,he⟩ := List.mem_filter.mp hj
      rw [← of_decide_eq_true he]
      exact hw j hj
    have hs' : ((ys ++ now) ++ later).Perm us := by
      rw [List.append_assoc]
      exact ((List.filter_append_perm q xs).append_left _).trans hs
    obtain ⟨he,hz⟩ := tick_spec (n := n+1) (M := M) hp hu (show 0 < 2 by omega) (by simp) hn hs'
      (by omega) hc hw' hg hm
    have width_double : 2*(u/2^(n+1)) = u/2^n := by rw [pow_succ]; ring
    rw [Nat.cast_ofNat,width_double] at he
    rw [width_double] at hz
    rw [carryRun,List.range_succ,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.foldl_cons,Box.Fine.carry]
    exact ih hs' (by omega) hl he hz


theorem run_spec (tag : ι ↪ ℕ) (i : ι) (hp : 0 < p) (hu : 0 < u) (hk : 0 < k)
    (hn : us.Nodup)
    (hw : ∀ j ∈ us, Box.Fine.Near p (u/2^level h (X.height j)) (X.height j)) :
    Model X tag i (2*(u/2^0)) (Box.Fine.column X p h u k us) us.length (depth X h us + 1)
      (run (problem X tag p h k i us)) := by
  have hg : Good X (u/2^(depth X h us)) [] (blank ι) := by
    constructor <;> simp [blank]
  have hm : Model X tag i (u/2^(depth X h us)) (blank ι) us.length 0 ([],[]) := by
    constructor <;> simp [blank,encode]
  have ha : us = us.filter (fun j => decide (level h (X.height j) ≤ depth X h us)) :=
    (List.filter_eq_self.mpr fun _ hj => decide_eq_true (level_le hj)).symm
  rw [run,problem_depth,Box.Fine.column]
  exact carryRun_spec hp hu hk hn hw (by simp) (by simp) ha hg hm

end DSA.Machine.Boxing.Fine
