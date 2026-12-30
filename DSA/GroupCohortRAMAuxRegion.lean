/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxInterface

@[expose] public section

namespace DSA.RAM.Grouping.AuxCatalogue
open Exact Exact.Term
open scoped DSA.RAM.Block
open Box Box.Auxiliary

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v d x y l : ℕ} {xs ys zs : List ι} {b c : ι} {P Q : ℕ → Prop}


/-! During the second pass, a packet touches only its own host and
offset cells, and a fresh box ordinal. This refinement of the global
write set lets the inductive proof preserve all preceding records. -/
def paint (D : Data ι B) (xs : List ι) (x j : ℕ) :=
  j = 5 ∨ (11 ≤ j ∧ j ≤ 18) ∨ side j ∨ (D.a ≤ j ∧ j < B) ∨
    (∃ d i, 9 ≤ d ∧ d ≤ 11 ∧ i ∈ xs ∧ j = loc d (D.tag i)) ∨
    (∃ d i, 12 ≤ d ∧ d ≤ 14 ∧ x ≤ i ∧ i < D.n ∧ j = loc d i)

abbrev Patch (D : Data ι B) (xs : List ι) (x : ℕ) := Area (paint D xs x)

theorem Patch.main (h : Patch D xs x m t) (hx : D.off ≤ x) (g : ∀ i ∈ xs, i ∈ D.S) :
    Area (work D) m t := by
  apply Area.mono h
  rintro j (rfl|e|e|e|⟨d,b,hd,he,hb,rfl⟩|⟨d,i,hd,he,hi,hk,rfl⟩)
  · exact .inl rfl
  · exact .inr (.inl (by omega))
  · unfold side at e; exact .inr (.inl (by omega))
  · exact .inr (.inr (.inl e))
  · exact .inr (.inr (.inr (.inl ⟨_,_,hd,he,g _ hb,rfl⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨_,_,hd,he,hx.trans hi,hk,rfl⟩))))

theorem Patch.widen (h : Patch D xs x m t) (hx : y ≤ x) (g : ∀ i ∈ xs, i ∈ ys) :
    Patch D ys y m t := by
  apply Area.mono h
  rintro j (rfl|e|e|e|⟨d,b,hd,he,hb,rfl⟩|⟨d,i,hd,he,hi,hk,rfl⟩)
  · exact .inl rfl
  · exact .inr (.inl e)
  · exact .inr (.inr (.inl e))
  · exact .inr (.inr (.inr (.inl e)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨_,_,hd,he,g _ hb,rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨_,_,hd,he,hx.trans hi,hk,rfl⟩))))

theorem Patch.extend (h : Patch D xs x m t) (g : Patch D ys (x+1) t u) :
    Patch D (xs++ys) x m u :=
  Area.trans (h.widen le_rfl (fun _ hi => List.mem_append_left _ hi))
    (g.widen (Nat.le_succ _) (fun _ hi => List.mem_append_right _ hi))

theorem Patch.scratch (h : Patch D xs x m t) (v : ℕ) (hi : 11 ≤ i ∧ i ≤ 18) :
    Patch D xs x m (write t i v) :=
  Area.set h _ (.inr (.inl hi))

theorem Patch.record (h : Patch D xs x m t) (v : ℕ) (hd : 12 ≤ d ∧ d ≤ 14)
    (hx : x < D.n) : Patch D xs x m (write t (loc d x) v) :=
  Area.set h _ (.inr (.inr (.inr (.inr (.inr ⟨_,_,hd.1,hd.2,le_rfl,hx,rfl⟩)))))

theorem Patch.host (h : Patch D xs x m t) (hb : b ∈ xs) :
    Patch D xs x m (write t (loc 9 (D.tag b)) x) :=
  Area.set h _ (.inr (.inr (.inr (.inr (.inl ⟨_,_,by decide,by decide,hb,rfl⟩)))))

theorem Patch.too (h : Patch D xs x m t) : t 19 = m 19 := by
  apply h
  have := D.low_addr
  rintro (e|e|e|e|⟨d,b,_,_,_,h⟩|⟨d,i,_,_,_,_,h⟩) <;> (try unfold side at *) <;>
    (try unfold loc at *) <;> omega

theorem Patch.slice (h : Patch D xs x m t) (hd : d = 15 ∨ d = 18) (hi : i < D.n) :
    t (loc d i) = m (loc d i) := by
  have := D.before (d:=d) (by omega) hi
  apply h
  rintro (e|e|e|e|⟨a,b,_,_,_,h⟩|⟨a,k,_,_,_,_,h⟩) <;> (try unfold side at *) <;>
    unfold loc at * <;> omega

theorem Patch.old (h : Patch D xs x m t) (hd : 12 ≤ d ∧ d ≤ 14) (hi : i < x)
    (hn : i < D.n) : t (loc d i) = m (loc d i) := by
  have := D.before (d:=d) (by omega) hn
  apply h
  rintro (e|e|e|e|⟨a,b,_,_,_,h⟩|⟨a,k,_,_,_,_,h⟩) <;> (try unfold side at *) <;>
    unfold loc at * <;> omega

theorem Patch.other (h : Patch D xs x m t) (hd : 9 ≤ d ∧ d ≤ 11)
    (hb : b ∉ xs) : t (loc d (D.tag b)) = m (loc d (D.tag b)) := by
  have := D.before (d:=d) (by omega) (D.tags b)
  apply h
  rintro (e|e|e|e|⟨a,c,_,_,hc,h⟩|⟨a,k,_,_,_,_,h⟩) <;> (try unfold side at *) <;>
    unfold loc at * <;> try omega
  exact hb ((D.tag.injective (show D.tag c = D.tag b by omega)) ▸ hc)

variable {C : D.Box}

theorem Record.keep (h : Record D m C i) (g : Patch D ys (i+1) m t) (hi : i < D.n)
    (hd : ∀ b ∈ C.val, b ∉ ys) : Record D t C i := by
  constructor
  · rw [g.old (by decide) (by omega) hi];exact h.start
  · rw [g.old (by decide) (by omega) hi];exact h.stop
  · rw [g.old (by decide) (by omega) hi];exact h.height
  · intro b hb
    rw [g.other (by decide) (hd _ hb),h.host _ hb]

theorem Placed.keep (h : Placed D m C) (g : Patch D ys y m t)
    (hd : ∀ b ∈ C.val, b ∉ ys) : Placed D t C := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨f,hf,fun b hb => ?_⟩
  rw [g.other (by decide) (hd _ hb),g.other (by decide) (hd _ hb)]
  exact he b hb

end DSA.RAM.Grouping.AuxCatalogue
