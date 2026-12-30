/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallGroupTime

@[expose] public section

/-!
# Exact machine summaries through all three grouping steps
-/
namespace DSA.Machine.Boxing.Fine
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box.Fine (Ledger)
open DSA.Box
open Algorithm (Trays Good join sing level depth level_le blank)
open Layers (Cells labels labels_time tag_exists labels_eq encode State Digits value valueFrom value_cons
  chosen record record_time select_eq owner_eq hue hue_eq hue_le container container_spec unique_group
  chosen_spec flatten_eq mem_eq Model stateCode)
open Layers (Result resultCode Problem problem Agrees merge merge_time)

open Box.Fine (index height last pair entry firstKey midKey endKey indices ends part key_bounds
  index_mem round_bound den_pos height_pos cube first_height)

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {tag : ι ↪ ℕ}
    {q m d c : ℕ} {h : ℚ} {i : ι} {xs : List ι}

def query (X : Instance ι) (tag : ι ↪ ℕ) (q : ℕ) (h : ℚ) (i : ι) (xs : List ι) : Query :=
  ((q,h),item X tag i,xs.map (item X tag))

omit [DecidableEq ι] in
theorem choose_digit :
    choose digit (query X tag q h i xs,m) =
      query X tag q h i (part xs (Box.Fine.digit X q h) m) := by
  simp only [choose,query,shard,part,List.filter_map]
  rfl

omit [DecidableEq ι] in
theorem choose_middle :
    choose middle (query X tag q h i xs,c) =
      query X tag q h i (part xs (Box.Fine.middle X q h) c) := by
  simp only [choose,query,shard,part,List.filter_map]
  rfl

omit [DecidableEq ι] in
theorem choose_outer :
    choose outer (query X tag q h i xs,d) =
      query X tag q h i (part xs (Box.Fine.outer X q h) d) := by
  simp only [choose,query,shard,part,List.filter_map]
  rfl

theorem columns_spec (tag : ι ↪ ℕ) (i : ι) (hq : 2 ≤ q) (hh : 0 < h) (hn : xs.Nodup)
    (hx : ∀ j ∈ xs, X.height j ≤ h)
    (hkey : ∀ j ∈ xs, Box.Fine.outer X q h j = d ∧ Box.Fine.middle X q h j = c) :
    Agrees X tag (pair q h d c) i xs (Box.Fine.columns X q h d c xs)
      (columns (query X tag q h i xs,d,c)) := by
  apply merge_spec (key := Box.Fine.digit X q h) (ks := indices q d c)
    (g := fun m => one (query X tag q h i xs,m)) (Box.Fine.indices_nodup _ _ _) hn
  · intro j hj
    exact Box.Fine.mem_indices.mpr ⟨index_mem hq (X.pos j) (hx j hj),hkey j hj⟩
  intro m hm
  obtain ⟨hm',hd,hc⟩ := Box.Fine.mem_indices.mp hm
  obtain ⟨ha,ha',_⟩ := key_bounds hq hm'
  have hu : 0 < entry q h m := div_pos (height_pos hq hh) (by exact_mod_cast den_pos hq hm')
  have hp := result_spec (X := X) (h := h) tag i (cube hq) hu ha ha'
    (hn.filter (fun j => decide (Box.Fine.digit X q h j = m))) (by
      intro j hj
      obtain ⟨hj',he⟩ := List.mem_filter.mp hj
      have hdig : index q h (X.height j) = m := of_decide_eq_true he
      rw [← hdig]
      exact round_bound hq (X.pos j) (hx j hj'))
  rw [first_height hq hm' h,hd,hc] at hp
  have he : radix q (firstKey q m) = firstKey q m := min_eq_right ha'
  unfold one
  rw [choose_digit]
  change Agrees _ _ _ _ _ _
    (result (entry q h m) (problem X tag (q^3) h (radix q (firstKey q m)) i
      (part xs (Box.Fine.digit X q h) m)))
  rw [he]
  exact hp

theorem row_spec (tag : ι ↪ ℕ) (i : ι) (hq : 2 ≤ q) (hh : 0 < h)
    (hd : d ∈ ends q) (hn : xs.Nodup) (hx : ∀ j ∈ xs, X.height j ≤ h)
    (hkey : ∀ j ∈ xs, Box.Fine.outer X q h j = d) :
    Agrees X tag (last q h d) i xs (Box.Fine.row X q h d xs)
      (row (query X tag q h i xs,d)) := by
  apply merge_spec (key := Box.Fine.middle X q h) (ks := Small.interval q)
    (g := fun c => midStep ((query X tag q h i xs,d),c)) (Box.Fine.interval_nodup _) hn
  · intro j hj
    exact Small.mem_interval.mpr (key_bounds hq (index_mem hq (X.pos j) (hx j hj))).2.2.1
  intro c hc
  have hn' : (part xs (Box.Fine.middle X q h) c).Nodup := hn.filter _
  have hp := columns_spec (X := X) (d := d) (c := c) tag i hq hh hn'
    (fun j hj => hx j (List.mem_filter.mp hj).1)
    (fun j hj => ⟨hkey j (List.mem_filter.mp hj).1,of_decide_eq_true (List.mem_filter.mp hj).2⟩)
  obtain ⟨hc₁,hc₂⟩ := Box.Fine.mid_bounds hq hc
  have ht := step_spec hp hn' (Box.Fine.pair_pos hq hh hd hc) hc₁
    (show 0 < q^3 by have := cube hq; omega)
  rw [Box.Fine.pair_eq hq hc d h] at ht
  have he : radix q c = c := min_eq_right hc₂
  unfold midStep
  dsimp only
  rw [choose_middle]
  change Agrees _ _ _ _ _ _
    (step (radix q c) (q^3) (pair q h d c) (item X tag i)
      (columns (query X tag q h i (part xs (Box.Fine.middle X q h) c),d,c)))
  rw [he]
  exact ht

theorem combined_spec (tag : ι ↪ ℕ) (i : ι) (hq : 2 ≤ q) (hh : 0 < h)
    (hn : xs.Nodup) (hx : ∀ j ∈ xs, X.height j ≤ h) :
    Agrees X tag (height q h) i xs (Box.Fine.pointwise X q h xs)
      (combined (query X tag q h i xs)) := by
  apply merge_spec (key := Box.Fine.outer X q h) (ks := ends q)
    (g := fun d => finalStep (query X tag q h i xs,d)) (Box.Fine.ends_nodup hq) hn
  · intro j hj
    exact (key_bounds hq (index_mem hq (X.pos j) (hx j hj))).2.2.2
  intro d hd
  have hn' : (part xs (Box.Fine.outer X q h) d).Nodup := hn.filter _
  have hp := row_spec (X := X) tag i hq hh hd hn'
    (fun j hj => hx j (List.mem_filter.mp hj).1)
    (fun j hj => of_decide_eq_true (List.mem_filter.mp hj).2)
  obtain ⟨hd₁,hd₂⟩ := Box.Fine.end_bounds hq hd
  have ht := step_spec hp hn' (Box.Fine.last_pos hq hh hd) hd₁
    (show 0 < q^3 by have := cube hq; omega)
  rw [Box.Fine.last_eq hq hd h] at ht
  have he : radix q d = d := min_eq_right hd₂
  unfold finalStep
  dsimp only
  rw [choose_outer]
  change Agrees _ _ _ _ _ _
    (step (radix q d) (q^3) (last q h d) (item X tag i)
      (row (query X tag q h i (part xs (Box.Fine.outer X q h) d),d)))
  rw [he]
  exact ht

end DSA.Machine.Boxing.Fine
