/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxSpec

@[expose] public section

namespace DSA.RAM.Grouping.AuxCatalogue
open Exact Exact.Term
open scoped DSA.RAM.Block
open Box Box.Auxiliary

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v d x y l : ℕ} {xs ys zs : List ι} {b c : ι} {P Q : ℕ → Prop}


theorem Data.low_addr (D : Data ι B) : 128 ≤ D.a := by
  have := D.space
  unfold loc at *
  omega

theorem Data.before (D : Data ι B) (hd : d < 32) (hi : i < D.n) : loc d i < D.a := by
  have := D.space
  unfold loc at *
  omega

theorem Data.len (D : Data ι B) : D.xs.length ≤ D.n := by have := D.limit;omega

theorem Data.count (D : Data ι B) : D.xs.length ≤ B := D.len.trans D.size

theorem Data.cap (D : Data ι B) : D.R+1 ≤ B :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos D.h)).trans D.bound

theorem Data.max_time (D : Data ι B) : D.h ≤ B :=
  (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos D.R)).trans D.bound)

theorem Data.legal (D : Data ι B) (hi : i < D.xs.length) :
    D.r D.xs[i] ≤ D.R := D.rows _ ((D.full _).mp (List.getElem_mem _))

theorem work.reg (D : Data ι B) (hj : j < 128) (h₁ : j ≠ 5)
    (h₂ : j < 11 ∨ (60 ≤ j ∧ j ≤ 65) ∨ j = 96) : ¬work D j := by
  have := D.low_addr
  rintro (e|e|e|⟨d,b,_,_,_,rfl⟩|⟨d,i,_,_,_,_,rfl⟩|⟨d,i,_,_,_,rfl⟩) <;>
    (try unfold loc at *) <;> omega

theorem work.after (D : Data ι B) (hj : B ≤ j) : ¬work D j := by
  have hs := D.space
  have ht := D.fits
  rintro (e|e|e|⟨d,b,h₁,h₂,_,rfl⟩|⟨d,i,_,_,_,_,rfl⟩|⟨d,i,_,_,_,rfl⟩)
  · unfold loc at *;omega
  · unfold loc at *;omega
  · omega
  · have := D.tags b
    unfold loc at *;omega
  · unfold loc at *;omega
  · unfold loc at *;omega

theorem work.col (D : Data ι B) (hd : d < 32) (he : d < 9 ∨ 18 < d)
    (hi : i < D.n) : ¬work D (loc d i) := by
  have := D.before hd hi
  rintro (e|e|e|⟨a,b,_,_,_,h⟩|⟨a,k,_,_,_,_,h⟩|⟨a,k,_,_,_,h⟩) <;> unfold loc at * <;> omega

theorem work.old (D : Data ι B) (hd : 12 ≤ d ∧ d ≤ 14)
    (hi : i < D.off) : ¬work D (loc d i) := by
  have := D.before (d:=d) (i:=i) (by omega) (by have := D.limit;omega)
  rintro (e|e|e|⟨a,b,_,_,_,h⟩|⟨a,k,_,_,_,_,h⟩|⟨a,k,_,_,_,h⟩) <;> unfold loc at * <;> omega

theorem work.ordinary (D : Data ι B) (hd : 9 ≤ d ∧ d ≤ 11)
    (hi : b ∉ D.S) : ¬work D (loc d (D.tag b)) := by
  have := D.before (d:=d) (by omega) (D.tags b)
  rintro (e|e|e|⟨a,c,_,_,hc,h⟩|⟨a,k,_,_,_,_,h⟩|⟨a,k,_,_,_,h⟩) <;> unfold loc at * <;> try omega
  exact hi ((D.tag.injective (show D.tag c = D.tag b by omega)) ▸ hc)

theorem Fields.keep (h : Fields D m) (g : Area (work D) m t) : Fields D t := by
  have hr {j : ℕ} := work.reg (j:=j) D
  have hc {d i : ℕ} := work.col (d:=d) (i:=i) D
  constructor
  · rw [g _ (hr (by decide) (by decide) (by decide))]; exact h.cap
  · exact (g _ (hr (by decide) (by decide) (by decide))).trans h.scale
  · exact (g _ (hr (by decide) (by decide) (by decide))).trans h.horizon
  · exact (g _ (hr (by decide) (by decide) (by decide))).trans h.tags
  · exact (g _ (hr (by decide) (by decide) (by decide))).trans h.base
  · intro j; rw [g _ (hc (by decide) (by decide) (D.tags j))];exact h.start j
  · intro j; rw [g _ (hc (by decide) (by decide) (D.tags j))];exact h.stop j
  · intro j; rw [g _ (hc (by decide) (by decide) (D.tags j))];exact h.weight j
  · intro j; rw [g _ (hc (by decide) (by decide) (D.tags j))];exact h.ends j

theorem Fields.beginning (h : Fields D m) (b : ι) : m (loc 3 (D.tag b)) ≤ D.h :=
  ((h.start _).le (h.stop _) D.unit).mpr (D.X.valid b).le |>.trans (h.ends b)

theorem Fields.cap_le (h : Fields D m) : m 0 ≤ B :=
  (Catalogue.scaled D.scale h.cap (pow_le_one₀ D.pos.le D.low)).trans D.high

def sortWork (D : Data ι B) (j : ℕ) :=
  j = 11 ∨ (97 ≤ j ∧ j ≤ 101) ∨ (D.a ≤ j ∧ j < B) ∨
    (∃ d i, (d = 15 ∨ d = 18) ∧ i < D.n ∧ j = loc d i)

abbrev SortFrame (D : Data ι B) := Area (sortWork D)

theorem SortFrame.main (h : SortFrame D m t) : Area (work D) m t := by
  apply Area.mono h
  rintro j (rfl|e|e|⟨d,i,hd,hi,rfl⟩)
  · exact .inr (.inl (by decide))
  · exact .inr (.inl (by omega))
  · exact .inr (.inr (.inl e))
  · exact .inr (.inr (.inr (.inr (.inr ⟨_,_,by omega,by omega,hi,rfl⟩))))

theorem sortWork.reg (D : Data ι B) (hj : j ≤ 54) (he : j ≠ 11) : ¬sortWork D j := by
  have := D.low_addr
  rintro (e|e|e|⟨d,i,_,_,rfl⟩) <;> (try unfold loc at *) <;> omega

theorem Input.keep (h : Input D m) (g : SortFrame D m t) : Input D t := by
  refine ⟨h.toFields.keep g.main,?_,?_,?_,?_,?_⟩
  · exact (g _ (sortWork.reg _ (by decide) (by decide))).trans h.count
  · exact (g _ (sortWork.reg _ (by decide) (by decide))).trans h.rows
  · exact (g _ (sortWork.reg _ (by decide) (by decide))).trans h.length
  · exact h.labels.keep g.main (fun _ hi => work.col D (by decide) (by decide) (hi.trans_le D.len))
  · intro j hj
    exact (g.main _ (work.col D (by decide) (by decide) (hj.trans_le D.len))).trans (h.values _ hj)

theorem SortFrame.tick (h : SortFrame D m t) (v : ℕ) : SortFrame D m (write t 11 v) :=
  Area.set h _ (.inl rfl)

end DSA.RAM.Grouping.AuxCatalogue
