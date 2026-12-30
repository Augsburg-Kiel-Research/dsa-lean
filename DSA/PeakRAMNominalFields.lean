/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMNominalCorrect

@[expose] public section

namespace DSA.RAM.Peak.Nominal
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

open Restore Reduction

variable {n d b w B : ℕ} [Nonempty (Fin n)] {X : Instance (Fin n)}
    {γ : Type} [Fintype γ] {Y : Instance γ} {l : Layout X d Y} {f : Fractions l}
    {e : γ ≃ Fin b} {hd : 0 < d} {m : Mem}

structure Persistent (X : Instance (Fin n)) (d w : ℕ) (m : Mem) : Prop where
  jobs : m 10 = n
  scale : m 60 = w
  common : m 61 = boxHeight d
  peak : m 62 = multiplier X d
  degree : m 63 = Restore.degree d
  reciprocal : m 64 = Restore.reciprocal (Restore.degree d)
  starts : ∀ i : Fin n, m (loc 3 i.val) = w * Near.left X i
  stops : ∀ i : Fin n, m (loc 4 i.val) = w * Near.right X i
  code : ∀ i : Fin n, m (loc 31 i.val) = observed X d i

structure Catalogue (f : Fractions l) (e : γ ≃ Fin b) (w : ℕ) (m : Mem) : Prop where
  count : m 5 = b
  first : ∀ j, Code w (Y.start j) (m (loc 12 (e j).val))
  last : ∀ j, Code w (Y.stop j) (m (loc 13 (e j).val))
  owner : ∀ i, m (loc 9 i.val.val) = (e (l.host i)).val
  num : ∀ i, m (loc 11 i.val.val) = f.num i
  den : ∀ i, m (loc 10 i.val.val) = f.den i

omit [Nonempty (Fin n)] [Fintype γ] in
theorem decode_time {z : ℕ} {a : ℚ} (h : Code w a z) (hj : ∃ t : ℕ, a = ↑t) :
    z = w*⌊a⌋₊ := by
  obtain ⟨t,rfl⟩ := hj
  rw [Nat.floor_natCast]
  unfold Code at h
  exact_mod_cast h.symm

theorem fields (hc : Compressed X d Y) (hd : 0 < d)
    (h : Persistent X d w m) (g : Catalogue f e w m) : (table hd f e w).Input m := by
  refine ⟨g.count,h.jobs,h.scale,h.common,h.peak,h.degree,h.reciprocal,h.starts,h.stops,h.code,
    ?_,?_,?_⟩
  · intro j
    obtain ⟨i,hi⟩ := (box_rows hc (e.symm j)).1
    have hh := g.first (e.symm j)
    rw [e.apply_symm_apply] at hh
    exact decode_time hh ⟨_,hi⟩
  · intro j
    obtain ⟨i,hi⟩ := (box_rows hc (e.symm j)).2
    have hh := g.last (e.symm j)
    rw [e.apply_symm_apply] at hh
    exact decode_time hh ⟨_,hi⟩
  intro i hi
  have hh := (zero X hd i).mp hi
  let k : ↥(Restore.selected X d) := ⟨i,hh⟩
  change m (loc 9 i.val) = ((packet hd l e).owner i).val ∧
    m (loc 11 i.val) = f.upper i ∧ m (loc 10 i.val) = f.lower i
  rw [Fractions.upper,Fractions.lower,dite_eq_left hh,dite_eq_left hh]
  exact ⟨(g.owner k).trans (owner_tiny hd l e k).symm,g.num k,g.den k⟩

theorem front (hc : Compressed X d Y) (hd : 0 < d)
    (f : Fractions l) (e : γ ≃ Fin b) (w : ℕ) :
    (table hd f e w).problem.toArray = prepared (packet hd l e) hd := by
  let F := table hd f e w
  let Z := reduced (packet hd l e) d hd
  have hl (k : Fin (size X d b)) : F.rank (F.left k) = Near.left Z k :=
    rank_eq (Z := Z) (rank_start hc f hd e w) (rank_stop hc f hd e w)
      (.inl k) _ (rank_start hc f hd e w k)
  have hr (k : Fin (size X d b)) : F.rank (F.right k) = Near.right Z k :=
    rank_eq (Z := Z) (rank_start hc f hd e w) (rank_stop hc f hd e w)
      (.inr k) _ (rank_stop hc f hd e w k)
  have hz : (Order.ranked Z F.height 0).input = prepared (packet hd l e) hd := rfl
  change F.problem.toArray = _
  rw [← hz,Order.Sheet.input_eq,Table.problem]
  simp only [hl,hr,Order.ranked,List.append_assoc,List.cons_append,List.nil_append,Nat.cast_zero]
  rfl

def insertOutput (tail ys : List ℤ) := (tail.take 5 ++ (ys ++ tail.drop 5)).toArray

theorem tail (hd : 0 < d) (f : Fractions l) (e : γ ≃ Fin b) (w : ℕ) (ys : List ℤ) :
    insertOutput (table hd f e w).back ys = backInput (encoding hd f e) ys := by
  rfl

end DSA.RAM.Peak.Nominal
