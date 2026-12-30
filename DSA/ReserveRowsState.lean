/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveMasks

/-!
# Row states from stopping periods

All points of one row use the same draw at a stop. A single row can be
analyzed by extending its choice to the strip and then restricting to
that row. Every selected gap and both guards are contained in one row,
so the restriction preserves the needed coherence properties.
-/

@[expose] public section

namespace DSA.Reserve

open Parameters

abbrev RowId (D : ℕ) := Fin (rows (base D))

namespace Mesh

variable {D : ℕ} (M : Mesh D)

def rowId (x : M.Atom) : RowId D :=
  ⟨M.index 0 x / (2*(base D)^6),by
    have := Address.base_pos M.large
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    simpa [cells,count] using M.index_lt 0 x⟩

theorem same_row {i : ℕ} {x y : M.Atom} (h : M.index i x = M.index i y) :
    M.rowId x = M.rowId y := by
  apply Fin.ext
  exact congrArg (· / (2*(base D)^6)) (M.index_nested (Nat.zero_le i) h)

def grid := (M.row (fun _ => False)).grid D

structure Data {A R : Type} (G : Grid A D) (id : A → R) where
  data : R → A → Status D
  coherent : ∀ r, G.Coherent (data r)

abbrev State := Data M.grid M.rowId

def State.value {M : Mesh D} (a : M.State) (x : M.Atom) := a.data (M.rowId x) x

theorem State.whole {M : Mesh D} (a : M.State) {x y : M.Atom}
    (h : M.index ((a.value x).index.val+1) x = M.index ((a.value x).index.val+1) y) :
    (a.value x).index = (a.value y).index := by
  have he := M.same_row h
  rw [State.value,State.value,← he]
  exact (a.coherent _).constant x y h

def initial (first : Fin D) (z : RowId D → Fin (Draw.samples D)) : M.State where
  data r := Grid.start first (z r)
  coherent r := M.grid.coherent_start first (z r)

theorem initial_point (first : Fin D) (z : RowId D → Fin (Draw.samples D)) (x : M.Atom) :
    ((M.initial first z).value x).point = .available first :=
  Grid.start_point first (z (M.rowId x)) x

/-- The current address cell of a point in the comparison. -/
def destination (x : M.Atom) (i : Fin D) : Address.Cell D :=
  M.atLevel ⟨i.val+1,by omega⟩ x

theorem destination_iff {x : M.Atom} {i : Fin D} {c : Address.Cell D} :
    M.destination x i = c ↔
      c.1.val = i.val+1 ∧ x ∈ M.fiber c.1.val c.2.val := by
  constructor
  · rintro rfl
    exact ⟨rfl,M.mem_fiber.mpr rfl⟩
  · obtain ⟨j,k⟩ := c
    rintro ⟨h,hx⟩
    change j.val = i.val+1 at h
    obtain rfl : j = ⟨i.val+1,Nat.succ_lt_succ (Nat.lt_succ_of_lt i.isLt)⟩ := Fin.ext h
    exact congrArg (Sigma.mk _) (Fin.ext (M.mem_fiber.mp hx))

end Mesh

/-- A row either continues or stops in a specified period with a given
uniform variate. -/
abbrev Stops (D : ℕ) := RowId D → Option (Finset ℚ × Fin (Draw.samples D))

def Stops.covers {D : ℕ} (σ : Stops D) (t : ℚ) : Prop :=
  ∀ r P z, σ r = some (P,z) → t ∈ P

end DSA.Reserve

namespace DSA.Parameters.Trial

open Finset Reserve Time

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H) (y : ι → ℚ) (d : ℕ) (σ : Stops D)

abbrev State := (T.mesh y).State

noncomputable def action (x : T.Atom y) : Status.Action D :=
  match σ ((T.mesh y).rowId x) with
  | none => none
  | some (P,z) => some ((T.selection y d P).mask.cutoff x,z)

noncomputable def advance (a : T.State y) : T.State y where
  data r := match σ r with
    | none => a.data r
    | some (P,z) => Grid.resample (a.data r) (T.selection y d P).mask z
  coherent r := by
    split
    · exact a.coherent r
    · exact (a.coherent r).step _ _

theorem advance_value (a : T.State y) (x : T.Atom y) :
    (T.advance y d σ a).value x = (a.value x).act (T.action y d σ x) := by
  simp only [Mesh.State.value,advance,action]
  cases σ ((T.mesh y).rowId x) with
  | none => rfl
  | some p => obtain ⟨P,z⟩ := p; rfl

variable {T y d} {P : Finset ℚ} {i u : Fin D} {g : Finset (T.Atom y)}

theorem chosen_row (h : T.chosen y d P i g)
    {x z : T.Atom y} (hx : x ∈ g) (hz : z ∈ g) :
    (T.mesh y).rowId x = (T.mesh y).rowId z := by
  obtain ⟨_,_,_,l,r,hh⟩ := h
  exact (T.mesh y).same_row ((hh.parent x (mem_union_left _ (mem_union_left _ hx))).trans
    (hh.parent z (mem_union_left _ (mem_union_left _ hz))).symm)

variable (T y d)

def used (a : T.State y) (u i : Fin D) (g : Finset (T.Atom y)) : Prop :=
  ∃ (P : Finset ℚ) (z : Fin (Draw.samples D)) (x : T.Atom y),
    x ∈ g ∧ σ ((T.mesh y).rowId x) = some (P,z) ∧ T.chosen y d P i g ∧
    (a.value x).threshold = u.val ∧ u ≤ i ∧ (a.value x).index = i

def useful (a : T.State y) (i : Fin D) (g : Finset (T.Atom y)) :=
  g.filter fun x => (a.value x).threshold ≤ i.val

variable {T y d σ} {a : T.State y} {x : T.Atom y}

theorem used_at (h : T.used y d σ a u i g) (hx : x ∈ g) :
    ∃ P z, σ ((T.mesh y).rowId x) = some (P,z) ∧ T.chosen y d P i g := by
  obtain ⟨P,z,w,hw,hs,hc,_⟩ := h
  exact ⟨P,z,by rw [chosen_row hc hx hw,hs],hc⟩

/-- The source and destination labels, old index and freeze all follow
from the actual row update at a useful point. -/
theorem used_status (h : T.used y d σ a u i g) (hx : x ∈ T.useful y a i g) :
    (a.value x).threshold = u.val ∧ (a.value x).index = i ∧
    (a.value x).hit (T.action y d σ x) = some (u,successor i) ∧
    (T.advance y d σ a).value x = ⟨i.val+1,i⟩ := by
  obtain ⟨P,z,w,hw,hs,hc,he,hu,hi⟩ := h
  obtain ⟨hx,ht⟩ := mem_filter.mp hx
  have hr := chosen_row hc hx hw
  let r := (T.mesh y).rowId w
  have eq : a.value x = a.data r x := by rw [Mesh.State.value,hr]
  have huse : (T.selection y d P).Used (a.data r) i g :=
    ⟨hc,w,hw,show (a.value w).threshold ≤ i.val by rw [he]; exact hu,hi⟩
  have hh : (a.data r x).threshold ≤ i.val := eq ▸ ht
  have sync := (a.coherent r).sync i x w
    ((T.selection y d P).same_parent huse.1 hx hw) hh
    (show (a.value w).threshold ≤ i.val by rw [he]; exact hu)
  have old : a.value x = a.value w := eq.trans sync
  have he' : (a.value x).threshold = u.val := by rw [old,he]
  have hi' : (a.value x).index = i := by rw [old,hi]
  have hf : (T.advance y d σ a).value x = ⟨i.val+1,i⟩ := by
    rw [advance_value,action,hr,hs,eq]
    exact (T.selection y d P).freeze (a.coherent r) huse hx hh z
  refine ⟨he',hi',Status.hit_eq he' hu hi' ?_,hf⟩
  rw [← advance_value,hf]

end DSA.Parameters.Trial
