/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupFit
public import DSA.VectorSort

@[expose] public section

namespace DSA.RAM.Grouping.Cohort
open Exact Exact.Term
open scoped DSA.RAM.Block

def U (n s h : ℕ) := (h+1)*n+(s+1)*(s+1)+n+s+1

structure Data (ι : Type) (B : ℕ) where
  X : Instance ι
  tag : ι ↪ ℕ
  xs : List ι
  n : ℕ
  s : ℕ
  h : ℕ
  w : ℕ
  a : ℕ
  τ : ℚ
  time : 0 < w
  scale : 0 < s
  positive : 0 < τ
  bound : U n s h ≤ B
  room : loc 0 n ≤ a
  nodup : xs.Nodup
  limit : xs.length ≤ n
  tag_lt : ∀ i ∈ xs, tag i < n
  mass : (xs.map X.height).sum ≤ 1

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v r d x : ℕ} {P Q : ℕ → Prop} {ys zs : List ι} {f : ι → ℕ}


def Data.cap (D : Data ι B) := U D.n D.s D.h

theorem Data.small (D : Data ι B) : D.n ≤ D.cap := by unfold Data.cap U; omega
theorem Data.large (D : Data ι B) : D.s ≤ D.cap := by unfold Data.cap U; omega
theorem Data.len (D : Data ι B) : D.xs.length ≤ B :=
  D.limit.trans (D.small.trans D.bound)
theorem Data.space (D : Data ι B) : 128 ≤ D.a := by
  have := D.room
  unfold loc at this
  omega

def Col (m : Mem) (d : ℕ) (as : List ℕ) :=
  ∀ j (hj : j < as.length), m (loc d j) = as[j]

structure Input (D : Data ι B) (m : Mem) : Prop where
  units : m 8 = D.s
  horizon : m 9 = D.h
  tags : m 10 = D.n
  cut : Code D.s (D.τ^3) (m 11)
  width : Code D.s (D.τ^6) (m 12)
  count : m 13 = D.xs.length
  base : m 96 = D.a
  labels : Col m 6 (D.xs.map D.tag)
  weight : ∀ i ∈ D.xs, Code D.s (D.X.height i) (m (loc 2 (D.tag i)))
  start : ∀ i ∈ D.xs, Code D.w (D.X.start i) (m (loc 3 (D.tag i)))
  stop : ∀ i ∈ D.xs, Code D.w (D.X.stop i) (m (loc 4 (D.tag i)))
  starts : ∀ i ∈ D.xs, m (loc 3 (D.tag i)) ≤ D.h
  stops : ∀ i ∈ D.xs, m (loc 4 (D.tag i)) ≤ D.h

/-- Only the result and work cells are disposable. Column writes must
stay inside the allocated table, including on recursive subinstances. -/
def Scratch (n a : ℕ) (P : ℕ → Prop) (j : ℕ) :=
  j = 5 ∨ (14 ≤ j ∧ j < 30) ∨ (97 ≤ j ∧ j < 102) ∨
    (a ≤ j ∧ j < a+3*n) ∨ ∃ d i, d < 32 ∧ P d ∧ i < n ∧ j = loc d i

def Frame (D : Data ι B) (P : ℕ → Prop) (m t : Mem) :=
  ∀ j, ¬Scratch D.n D.a P j → t j = m j

def Empty (_ : ℕ) := False

theorem Frame.refl (D : Data ι B) (P : ℕ → Prop) (m : Mem) : Frame D P m m :=
  fun _ _ => rfl

theorem Frame.trans (h : Frame D P m t) (h' : Frame D P t u) : Frame D P m u :=
  fun j hj => (h' j hj).trans (h j hj)

theorem Frame.mono (h : Frame D P m t) (hp : ∀ d, P d → Q d) : Frame D Q m t := by
  refine fun j hj => h j (fun he => hj ?_)
  rcases he with e|e|e|e|⟨d,i,hd,he,hi,hj⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (Or.inl e))
  · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_,_,hd,hp d he,hi,hj⟩)))

theorem Frame.any (h : Frame D Empty m t) (Q : ℕ → Prop) : Frame D Q m t :=
  h.mono (fun _ h => False.elim h)

theorem Frame.reg (h : Frame D P m t) (i : ℕ) (hi : i < 128)
    (h' : i ≠ 5 ∧ (i < 14 ∨ 30 ≤ i) ∧ (i < 97 ∨ 102 ≤ i)) : t i = m i := by
  apply h
  have := D.space
  rintro (e|e|e|e|⟨d,j,_,_,_,rfl⟩) <;> unfold loc at * <;> omega

theorem Frame.col (h : Frame D P m t) (hd : d < 32) (hp : ¬P d) (hi : i < D.n) :
    t (loc d i) = m (loc d i) := by
  apply h
  have := D.room
  rintro (e|e|e|e|⟨d',j,hd',hp',hj,he⟩) <;> unfold loc at * <;> try omega
  have : d = d' := by omega
  exact hp (this.symm ▸ hp')

theorem Frame.write (h : Frame D P m t) (x : ℕ) (hi : Scratch D.n D.a P i) :
    Frame D P m (Exact.write t i x) := by
  intro j hj
  rw [write_ne (by rintro rfl; contradiction),h _ hj]

theorem Frame.low (h : Frame D P m t) (x : ℕ) (hi : 14 ≤ i ∧ i < 30) :
    Frame D P m (Exact.write t i x) := h.write x (.inr (.inl hi))

theorem Frame.table (h : Frame D P m t) (x : ℕ) (hd : d < 32) (hp : P d)
    (hi : i < D.n) : Frame D P m (Exact.write t (loc d i) x) :=
  h.write x (.inr (.inr (.inr (.inr ⟨d,i,hd,hp,hi,rfl⟩))))

theorem Input.preserve (h : Input D m) (g : Frame D P m t)
    (hp : ¬P 2 ∧ ¬P 3 ∧ ¬P 4 ∧ ¬P 6) : Input D t := by
  obtain ⟨h₂,h₃,h₄,h₆⟩ := hp
  have c (d : ℕ) (hd : d < 32) (hh : ¬P d) (i) (hi : i ∈ D.xs) :=
    g.col hd hh (D.tag_lt i hi)
  constructor
  · exact (g.reg 8 (by decide) (by decide)).trans h.units
  · exact (g.reg 9 (by decide) (by decide)).trans h.horizon
  · exact (g.reg 10 (by decide) (by decide)).trans h.tags
  · rw [g.reg 11 (by decide) (by decide)]; exact h.cut
  · rw [g.reg 12 (by decide) (by decide)]; exact h.width
  · exact (g.reg 13 (by decide) (by decide)).trans h.count
  · exact (g.reg 96 (by decide) (by decide)).trans h.base
  · intro j hj
    have := D.limit
    rw [g.col (by decide) h₆ (by simp at hj;omega),h.labels _ hj]
  · intro i hi; rw [c 2 (by decide) h₂ i hi]; exact h.weight _ hi
  · intro i hi; rw [c 3 (by decide) h₃ i hi]; exact h.start _ hi
  · intro i hi; rw [c 4 (by decide) h₄ i hi]; exact h.stop _ hi
  · intro i hi; rw [c 3 (by decide) h₃ i hi]; exact h.starts _ hi
  · intro i hi; rw [c 4 (by decide) h₄ i hi]; exact h.stops _ hi

theorem Input.safe (h : Input D m) (g : Frame D Empty m t) : Input D t :=
  h.preserve g ⟨id,id,id,id⟩

def row (d : ℕ) (i : E) := E.get (addr d i)
def label (i : E) := row 6 i

theorem Input.label (h : Input D m) {e : E} (he : Term B I m e j) (hj : j < D.xs.length) :
    Term B I m (Cohort.label e) (D.tag D.xs[j]) := by
  have hh := h.labels j (by simpa using hj)
  rw [List.getElem_map] at hh
  exact (at_loc he 6).get hh

end DSA.RAM.Grouping.Cohort
