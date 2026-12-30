/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMLast

@[expose] public section

namespace DSA.RAM.Grouping.Cohort
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v r d x : ℕ} {P Q : ℕ → Prop} {ys zs : List ι} {f : ι → ℕ}


theorem dedup_order {K : Type} [DecidableEq K] {p : ι → ℕ} {e : ι → K} {q : K → ℕ}
    (hs : ys.Pairwise (fun i j => p i < p j))
    (hl : ∀ i ∈ ys, p i ≤ q (e i))
    (he : ∀ i ∈ ys, ∃ j ∈ ys, e j = e i ∧ q (e i) = p j) :
    (ys.map e).dedup.Pairwise (fun a b => q a < q b) := by
  induction ys with
  | nil => simp
  | cons i ys ih =>
    obtain ⟨hb,hs⟩ := List.pairwise_cons.mp hs
    have hu := fun j (hj : j ∈ ys) => hl j (List.mem_cons_of_mem _ hj)
    have hv (j) (hj : j ∈ ys) : ∃ k ∈ ys, e k = e j ∧ q (e j) = p k := by
      obtain ⟨k,hk,hk',h⟩ := he j (List.mem_cons_of_mem _ hj)
      rcases List.mem_cons.mp hk with rfl|hk
      · have := hb j hj
        have := hu j hj
        omega
      exact ⟨k,hk,hk',h⟩
    rw [List.map_cons,List.dedup_cons]
    split
    · exact ih hs hu hv
    next hn =>
      refine List.pairwise_cons.mpr ⟨?_,ih hs hu hv⟩
      intro k hk
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hk)
      obtain ⟨a,ha,ha',h⟩ := he i List.mem_cons_self
      rcases List.mem_cons.mp ha with rfl|ha
      · exact h.trans_lt ((hb j hj).trans_le (hu j hj))
      · exact (hn (List.mem_map.mpr ⟨a,ha,ha'⟩)).elim

variable [DecidableEq ι]

abbrev Cell := ℕ × ℕ
def residuals (D : Data ι B) := D.xs.filter (resid D)
def ordinary (D : Data ι B) := D.xs.filter fun i => !resid D i
def cells (D : Data ι B) := ((ordinary D).map (code D)).dedup
def fiber (D : Data ι B) (k : Cell) :=
  (ordinary D).filter fun i => decide (code D i = k)
def groups (D : Data ι B) := (cells D).map (fiber D)
def stream (D : Data ι B) := residuals D ++ (groups D).flatten

theorem split_eq (D : Data ι B) :
    splitCohort D.X D.tag D.τ D.xs = (residuals D,groups D) := rfl

theorem ordinary_mem {i : ι} : i ∈ ordinary D ↔ i ∈ D.xs ∧ resid D i = false := by
  simp [ordinary]

theorem fiber_mem {i : ι} {k : Cell} :
    i ∈ fiber D k ↔ i ∈ ordinary D ∧ code D i = k := by simp [fiber]

theorem cell_mem {k : Cell} :
    k ∈ cells D ↔ ∃ i ∈ ordinary D, code D i = k := by simp [cells]

theorem fiber_ne {k : Cell} (hk : k ∈ cells D) : fiber D k ≠ [] := by
  obtain ⟨i,hi,he⟩ := cell_mem.mp hk
  exact List.ne_nil_of_mem (fiber_mem.mpr ⟨hi,he⟩)

theorem ordinary_perm (D : Data ι B) : (groups D).flatten.Perm (ordinary D) := by
  have hn : (ordinary D).Nodup := D.nodup.filter (fun i => !resid D i)
  have hc : (cells D).Nodup := List.nodup_dedup _
  have hg : (groups D).flatten.Nodup := by
    refine List.nodup_flatten.mpr ⟨?_,?_⟩
    · intro s hs
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hs
      exact hn.filter _
    · rw [groups,List.pairwise_map]
      refine hc.imp ?_
      intro k l he
      apply List.disjoint_left.mpr
      exact fun _ h h' => he ((fiber_mem.mp h).2.symm.trans (fiber_mem.mp h').2)
  rw [List.perm_ext_iff_of_nodup hg hn]
  intro i
  constructor
  · intro hi
    obtain ⟨s,hs,hi⟩ := List.mem_flatten.mp hi
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hs
    exact (fiber_mem.mp hi).1
  · intro hi
    have hk : code D i ∈ cells D := cell_mem.mpr ⟨_,hi,rfl⟩
    exact List.mem_flatten.mpr ⟨fiber D (code D i),List.mem_map.mpr ⟨_,hk,rfl⟩,
      fiber_mem.mpr ⟨hi,rfl⟩⟩

theorem stream_perm (D : Data ι B) : (stream D).Perm D.xs :=
  ((ordinary_perm D).append_left _).trans (List.filter_append_perm (resid D) _)

def priority (D : Data ι B) (k : Cell) := markOf D (k.1*(D.s+1)+k.2+1)
def finalKey (D : Data ι B) := mask D (mark D)

theorem priority_eq {i : ι} (hi : i ∈ ordinary D) : priority D (code D i) = mark D i := by
  simp only [mark,key,mask,(ordinary_mem.mp hi).2,Bool.false_eq_true,ite_false]
  rfl

theorem priority_pos {k : Cell} (h : k ∈ cells D) : 0 < priority D k := by
  obtain ⟨i,hi,rfl⟩ := cell_mem.mp h
  rw [priority_eq hi]
  exact lt_of_lt_of_le (Nat.succ_pos _) (mark_ge (ordinary_mem.mp hi).1)

theorem fiber_key {i : ι} {k : Cell} (hi : i ∈ fiber D k) : finalKey D i = priority D k := by
  obtain ⟨hxx,rfl⟩ := fiber_mem.mp hi
  simp [finalKey,mask,(ordinary_mem.mp hxx).2,priority_eq hxx]

theorem residual_key {i : ι} (hi : i ∈ residuals D) : finalKey D i = 0 := by
  simp [finalKey,mask,(List.mem_filter.mp hi).2]

theorem priority_order (g : Grid D m) :
    (cells D).Pairwise (fun a b => priority D a < priority D b) := by
  apply dedup_order (p := fun i => D.pos i + 1)
  · exact (D.pos_order.filter _).imp (fun h => Nat.succ_lt_succ h)
  · intro i hi
    rw [priority_eq hi]
    exact mark_ge (ordinary_mem.mp hi).1
  · intro i hi
    rw [priority_eq hi]
    obtain ⟨hi,hi'⟩ := ordinary_mem.mp hi
    obtain ⟨j,hj,he,hh⟩ := mark_hit hi
    have hj' : resid D j = false := by
      apply Bool.eq_false_iff.mpr
      intro hj'
      have hh := (key_zero D i).mp (he.symm.trans ((key_zero D j).mpr hj'))
      simp [hi'] at hh
    exact ⟨j,ordinary_mem.mpr ⟨hj,hj'⟩,(key_eq g hj hi hj' hi').mp he,hh⟩

theorem stream_order (g : Grid D m) : (stream D).Pairwise (By D (finalKey D)) := by
  refine List.pairwise_append.mpr ⟨?_,List.pairwise_flatten.mpr ⟨?_,?_⟩,?_⟩
  · exact (D.pos_order.filter _).imp_of_mem (fun hi hj h =>
      .inr ⟨(residual_key hi).trans (residual_key hj).symm,h⟩)
  · intro s hs
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hs
    exact ((D.pos_order.filter _).filter _).imp_of_mem (fun hi hj h =>
      .inr ⟨(fiber_key hi).trans (fiber_key hj).symm,h⟩)
  · rw [groups,List.pairwise_map]
    apply (priority_order g).imp
    intro k l h i hi j hj
    exact .inl ((fiber_key hi).trans_lt (h.trans_eq (fiber_key hj).symm))
  · intro i hi j hj
    obtain ⟨s,hs,hj⟩ := List.mem_flatten.mp hj
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hs
    exact .inl ((residual_key hi).trans_lt ((priority_pos hk).trans_eq (fiber_key hj).symm))

end DSA.RAM.Grouping.Cohort
