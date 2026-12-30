/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
The table algorithm and its complexity certificates adapt the pinned
CslibFrontier MultiTape/Complexity/PolyTime/RotationMap modules.
-/
module
public import DSA.Hardness.ExpansionFamily
public import CslibFrontier.Foundations.Combinatorics.Expander.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Complete rotation tables for bounded occurrence

Each table used to update the next level has one row per vertex and
one entry per port in that row. Both the next vertex and the return
port are needed by the second step of the squared rotation.
-/

namespace DSA.Hardness.Expansion
open Cslib

/-- A complete rotation table: a row for each numbered vertex and each fixed edge label. -/
abbrev TowerTable (D : Type) := List ((D × D) → ℕ × (D × D))

namespace TowerTable

variable {D : Type} {b : ℕ}

/-- Read a rotation, returning vertex zero with the same label for an out-of-range row. -/
def lookup (table : TowerTable D) (vertex : ℕ) (label : D × D) : ℕ × (D × D) :=
  (table.getD vertex (fun label => (0, label))) label

/-- Every stored neighbor is a valid vertex of the table. -/
def Valid (table : TowerTable D) : Prop :=
  ∀ row ∈ table, ∀ label, (row label).1 < table.length

/-- The fixed base, squared, gives the initial rotation table. -/
def initial (H : RotationMap (Fin b) D) : TowerTable D :=
  List.ofFn fun vertex : Fin b => fun label =>
    let first := H.rot (vertex, label.1)
    let last := H.rot (first.1, label.2)
    (last.1.val, (last.2, first.2))

/-- A row of the next square-and-zig-zag level, with arithmetic vertex numbering. -/
def nextRow (H : RotationMap (Fin b) D) (e : Fin b ≃ (Fin 2 → D × D))
    (hb : 0 < b) (table : TowerTable D) (vertex : ℕ) (label : D × D) : ℕ × (D × D) :=
  let first := H.rot (⟨vertex % b, Nat.mod_lt _ hb⟩, label.1)
  let middle₁ := table.lookup (vertex / b) (e first.1 0)
  let middle₂ := table.lookup middle₁.1 (e first.1 1)
  let last := H.rot (e.symm ![middle₂.2, middle₁.2], label.2)
  (middle₂.1 * b + last.1.val, (last.2, first.2))

/-- Construct every row of the next level from the preceding table. -/
def next (H : RotationMap (Fin b) D) (e : Fin b ≃ (Fin 2 → D × D))
    (hb : 0 < b) (table : TowerTable D) : TowerTable D :=
  (List.range (table.length * b)).map (nextRow H e hb table)

/-- Construct the tower level selected by the ceiling logarithm of the requested size. -/
def build (H : RotationMap (Fin b) D) (e : Fin b ≃ (Fin 2 → D × D))
    (hb : 0 < b) (size : ℕ) : TowerTable D :=
  (next H e hb)^[Nat.clog b size - 1] (initial H)

/-- The initial table has one row for each of the `b` base vertices. -/
@[simp] theorem length_initial (H : RotationMap (Fin b) D) : (initial H).length = b :=
  List.length_ofFn

/-- The next level has `b` rows for each row of the table. -/
@[simp] theorem length_next (H : RotationMap (Fin b) D) (e : Fin b ≃ (Fin 2 → D × D))
    (hb : 0 < b) (table : TowerTable D) : (next H e hb table).length = table.length * b := by
  simp [next]

/-- The initial table stores valid neighbors. -/
theorem valid_initial (H : RotationMap (Fin b) D) : (initial H).Valid := by
  intro row hrow label
  obtain ⟨vertex, rfl⟩ := List.mem_ofFn.mp hrow
  simpa only [length_initial] using (H.rot ((H.rot (vertex, label.1)).1, label.2)).1.isLt

/-- Lookup at a valid row returns a valid neighbor. -/
theorem Valid.lookup_lt {table : TowerTable D} (h : table.Valid) {vertex : ℕ}
    (hv : vertex < table.length) (label : D × D) :
    (table.lookup vertex label).1 < table.length := by
  unfold lookup
  rw [List.getD_eq_getElem _ _ hv]
  exact h _ (List.getElem_mem hv) label

/-- One complete level preserves the range of every neighbor. -/
theorem Valid.next {table : TowerTable D} (h : table.Valid)
    (H : RotationMap (Fin b) D) (e : Fin b ≃ (Fin 2 → D × D)) (hb : 0 < b) :
    (next H e hb table).Valid := by
  intro row hrow label
  obtain ⟨vertex, hvertex, rfl⟩ := List.mem_map.mp hrow
  have hv : vertex / b < table.length := (Nat.div_lt_iff_lt_mul hb).mpr (List.mem_range.mp hvertex)
  let s := (H.rot (⟨vertex % b, Nat.mod_lt _ hb⟩, label.1)).1
  have h₂ := h.lookup_lt (h.lookup_lt hv (e s 0)) (e s 1)
  dsimp only [nextRow]
  rw [length_next]
  have hlast := (H.rot (e.symm ![(table.lookup (table.lookup (vertex / b) (e s 0)).1 (e s 1)).2,
    (table.lookup (vertex / b) (e s 0)).2], label.2)).1.isLt
  nlinarith

/-- The complete table after `level` rounds has exactly the tower's vertex count. -/
theorem length_iterate (H : RotationMap (Fin b) D) (e : Fin b ≃ (Fin 2 → D × D))
    (hb : 0 < b) (level : ℕ) :
    ((next H e hb)^[level] (initial H)).length = b ^ (level + 1) := by
  induction level with
  | zero => simp
  | succ level ih => rw [Function.iterate_succ_apply', length_next, ih, pow_succ b (level + 1)]

/-- Every intermediate level stores valid neighbor indices. -/
theorem valid_iterate (H : RotationMap (Fin b) D) (e : Fin b ≃ (Fin 2 → D × D))
    (hb : 0 < b) (level : ℕ) : ((next H e hb)^[level] (initial H)).Valid := by
  induction level with
  | zero => exact valid_initial H
  | succ level ih =>
    simpa only [Function.iterate_succ_apply'] using ih.next H e hb

theorem lookup_initial (H : RotationMap (Fin b) D) (vertex : Fin b) (label : D × D) :
    (initial H).lookup vertex.val label =
      let step₁ := H.rot (vertex, label.1)
      let step₂ := H.rot (step₁.1, label.2)
      (step₂.1.val, (step₂.2, step₁.2)) := by
  simp [lookup, initial, vertex.isLt]

theorem lookup_next (H : RotationMap (Fin b) D)
    (e : Fin b ≃ (Fin 2 → D × D)) (hb : 0 < b) (table : TowerTable D)
    {vertex : ℕ} (hv : vertex < table.length * b) (label : D × D) :
    (next H e hb table).lookup vertex label = nextRow H e hb table vertex label := by
  simp [lookup, next, hv]


end TowerTable
end DSA.Hardness.Expansion
