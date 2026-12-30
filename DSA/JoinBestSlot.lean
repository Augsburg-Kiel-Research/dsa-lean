/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinOutsideTape

@[expose] public section

/-!
# Choosing a slot with minimum maximum outside height

For every nonempty live set, its latest start time preserves all live
requests. The additional candidate zero handles the empty live set.
-/
namespace DSA.Join.Pivot.Outside
open Machine Sparse
open Machine.Boxing (Item itemCode)
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def candidates (xs : List Row) := 0 :: xs.map Prod.fst
def score (xs : List Row) (t : ℚ) := high (outside t xs.zipIdx)
def winners (xs : List Row) := (candidates xs).filter fun t =>
  (candidates xs).all fun u => decide (score xs t ≤ score xs u)
def best (xs : List Row) := (winners xs).headD 0
def optimize (xs : List Row) := run (best xs,xs)

theorem wins (xs : List Row) (u : ℚ) (hu : u ∈ candidates xs) :
    score xs (best xs) ≤ score xs u := by
  obtain ⟨t,ht,hm⟩ := Finset.exists_min_image (candidates xs).toFinset (score xs)
    ⟨u,List.mem_toFinset.mpr hu⟩
  have hw : t ∈ winners xs := List.mem_filter.mpr ⟨List.mem_toFinset.mp ht,
    List.all_eq_true.mpr (fun _ hj => decide_eq_true (hm _ (List.mem_toFinset.mpr hj)))⟩
  have hh : best xs ∈ winners xs := by
    unfold best
    cases he : winners xs with
    | nil => simp [he] at hw
    | cons => exact List.mem_cons_self ..
  exact of_decide_eq_true (List.all_eq_true.mp (List.mem_filter.mp hh).2 _ hu)

theorem best_spec {n : ℕ} (X : Instance (Fin n)) (t : ℚ) :
    score (rows X) (best (rows X)) ≤ score (rows X) t := by
  obtain ⟨u,hu,hl⟩ : ∃ u ∈ candidates (rows X), ∀ j, X.Active j t → X.Active j u := by
    by_cases ht : (X.live t).Nonempty
    · obtain ⟨i,hi,hm⟩ := Finset.exists_max_image (X.live t) X.start ht
      refine ⟨X.start i, List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩),?_⟩
      exact fun j hj => ⟨hm j (X.mem_live.mpr hj),(X.mem_live.mp hi).1.trans_lt hj.2⟩
    · exact ⟨0,List.mem_cons_self ..,fun j hj => (ht ⟨j,X.mem_live.mpr hj⟩).elim⟩
  have hb := (high_le X t _).mp le_rfl
  exact (wins _ u hu).trans ((high_le X u _).mpr ⟨hb.1,
    fun j hj => hb.2 j (fun he => hj (hl j he))⟩)

abbrev code := encList rowCode
abbrev atCode := encProd code encRat

theorem candidates_time : ComputableInPolyTime candidates code (encList encRat) :=
  (cons encRat).comp ((const 0).prod (ComputableInPolyTime.map (fst encRat (encProd encRat encRat))))

theorem score_time : ComputableInPolyTime (fun p : List Row × ℚ => score p.1 p.2)
    atCode encRat := by
  have hp := id' (encIn := atCode)
  have hx := (zipIdx rowCode).comp hp.fst'
  have hh := high_time.comp (outside_time.comp (hp.snd'.prod hx))
  exact hh.of_enc_eq (fun _ => rfl)

theorem best_time : ComputableInPolyTime best code encRat := by
  have hp := fst atCode encRat
  have hb := rat_le' (score_time.comp hp) (score_time.comp (hp.fst'.prod (snd _ _)))
  have ht := allWith hb id' (candidates_time.comp (fst code encRat))
  exact (headD (encA := encRat) (encL := encList encRat) 0).comp
    (filterWith ht id' candidates_time)

theorem optimal_slot :
    ComputableInPolyTime optimize code outputCode ∧
    ∀ {n : ℕ} (X : Instance (Fin n)),
      let h := score (rows X) (best (rows X))
      (∀ t, h ≤ score (rows X) t) ∧
      ∃ E : ℚ, 0 ≤ E ∧ packed X (X.peak+E) (optimize (rows X)) ∧
        E^11 ≤ (10^28)^11 * h^3 * (Box.Algorithm.level X.peak h + 1)^12 * X.peak^8 :=
  ⟨run_time.comp (best_time.prod id'),fun X => ⟨best_spec X,run_spec X _⟩⟩

end DSA.Join.Pivot.Outside
