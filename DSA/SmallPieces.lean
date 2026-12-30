/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallRun

@[expose] public section

/-!
# Converting ledger entries into auxiliary boxes

Split each occupied box at every temporal hole. Thus a box contributes to
the new load only when its ledger has a live entry.
-/
namespace DSA.Box.Fine
open Finset
open Algorithm (pieces pieces_spec color color_spec)

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {b e : ℕ}
    {a : Ledger ι} {xs : List ι}

def cells (a : Ledger ι) (i : ι) := jobs (a.filter fun r => decide (r.2 = i))

def split (X : Instance ι) (a : Ledger ι) (i : ι) :=
  pieces X (cells a i).length (cells a i)

def auxiliary (X : Instance ι) (a : Ledger ι) := (names a).dedup.flatMap (split X a)

theorem split_spec (X : Instance ι) (a : Ledger ι) (i : ι) :
    Pieces X (cells a i) (split X a i) := pieces_spec _ _ _ le_rfl

theorem cells_perm (a : Ledger ι) (h : xs.Nodup) :
    (xs.flatMap (cells a)).Perm (jobs (a.filter fun r => decide (r.2 ∈ xs))) := by
  induction xs with
  | nil => simp [jobs]
  | cons i xs ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp h
    let ys := a.filter fun r => decide (r.2 ∈ i::xs)
    let p : ι × ι → Bool := fun r => decide (r.2 = i)
    have h₁ : jobs (ys.filter p) = cells a i := by
      unfold cells ys
      rw [List.filter_filter]
      congr 1
      apply List.filter_congr
      intro r _
      by_cases he : r.2 = i <;> simp [p,he]
    have h₂ : ys.filter (fun r => !p r) = a.filter (fun r => decide (r.2 ∈ xs)) := by
      unfold ys
      rw [List.filter_filter]
      apply List.filter_congr
      intro r _
      by_cases he : r.2 = i <;> simp [p,he,hi]
    rw [List.flatMap_cons]
    have hp : (jobs (ys.filter p ++ ys.filter fun r => !p r)).Perm (jobs ys) :=
      (List.filter_append_perm p ys).map _
    rw [jobs_add,h₁,h₂] at hp
    exact ((ih hn).append_left _).trans hp

theorem auxiliary_perm (X : Instance ι) (a : Ledger ι) :
    (auxiliary X a).flatten.Perm (jobs a) := by
  have hp := cells_perm a (List.nodup_dedup (names a))
  have he : a.filter (fun r => decide (r.2 ∈ (names a).dedup)) = a :=
    List.filter_eq_self.mpr fun r hr => decide_eq_true (List.mem_dedup.mpr (pair_name hr))
  rw [he] at hp
  apply List.Perm.trans _ hp
  suffices ∀ ys : List ι, (ys.flatMap (split X a)).flatten.Perm (ys.flatMap (cells a)) from
    this _
  intro ys
  induction ys with
  | nil => simp
  | cons i ys ih =>
    rw [List.flatMap_cons,List.flatten_append,List.flatMap_cons]
    exact (split_spec X a i).perm.append ih

theorem cells_live (X : Instance ι) (a : Ledger ι) (i : ι) (t : ℚ) :
    units (active X t) (cells a i) = (live X t a).count i := by
  simp only [units,cells,jobs,List.filter_map,List.length_map,live,names,
    List.count_eq_length_filter,List.filter_filter,Function.comp_def]
  congr 1
  apply List.filter_congr
  intro r _
  by_cases h : r.2 = i <;> simp [h,beq_eq_false_iff_ne.mpr]

theorem auxiliary_room (h : Valid X b e a) {ys : List ι} (hy : ys ∈ auxiliary X a) :
    Room X b ys := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hy
  have hp : Peak X b (cells a i) := fun t => by rw [cells_live]; exact (h.load t).1 i
  have hf := color_spec ∅ hp.here_le
  have sub (j : ι) (hj : j ∈ ys) : j ∈ (cells a i).toFinset :=
    List.mem_toFinset.mpr ((split_spec X a i).perm.mem_iff.mp
      (List.mem_flatten.mpr ⟨ys,hi,hj⟩))
  exact ⟨(split_spec X a i).nonempty _ hi,color X ∅ (cells a i),
    fun j hj => by simpa using hf.bound j (sub j hj),
    fun j hj l hl => hf.sep j (sub j hj) l (sub l hl)⟩

theorem auxiliary_load (h : Valid X b e a) (t : ℚ) :
    committed X b t (auxiliary X a) ≤ units (active X t) (jobs a) + e := by
  let p : ι → Bool := fun i => decide (i ∈ live X t a)
  have he (ys : List ι) : units (hull X t) (ys.flatMap (split X a)) ≤ (ys.filter p).length := by
    induction ys with
    | nil => simp [units]
    | cons i ys ih =>
      rw [List.flatMap_cons,units_append,List.filter_cons]
      by_cases hp : p i = true
      · rw [ite_eq_left hp,List.length_cons]
        have := (split_spec X a i).one t
        omega
      rw [ite_eq_right hp,(split_spec X a i).zero t,zero_add]
      · exact ih
      intro j hj hat
      have hpos : 0 < (live X t a).count i := by
        rw [← cells_live]
        exact units_pos.mpr ⟨j,hj,decide_eq_true hat⟩
      exact hp (decide_eq_true (List.count_pos_iff.mp hpos))
  have hc : ((names a).dedup.filter p).length ≤ (live X t a).toFinset.card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_dedup _).filter p)]
    exact card_le_card fun i hi =>
      List.mem_toFinset.mpr (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hi)).2)
  rw [← live_length]
  exact (Nat.mul_le_mul_left b ((he _).trans hc)).trans (h.load t).2

end DSA.Box.Fine
