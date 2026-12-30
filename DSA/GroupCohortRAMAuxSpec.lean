/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxPackets

@[expose] public section

namespace DSA.RAM.Grouping.AuxCatalogue
open Exact Exact.Term
open scoped DSA.RAM.Block
open Box Box.Auxiliary


/-! Public interface for the auxiliary catalogue. Ordinals in the
auxiliary catalogue follow all previously occupied ordinary ordinals.
All addresses below the scratch pointer except the stated output cells,
local registers and temporary columns are protected. -/

def U (R h : ℕ) := (R+1)*(h+1)

structure Data (ι : Type) (B : ℕ) where
  X : Instance ι
  tag : ι ↪ ℕ
  S : Finset ι
  xs : List ι
  r : ι → ℕ
  n : ℕ
  off : ℕ
  R : ℕ
  s : ℕ
  w : ℕ
  h : ℕ
  a : ℕ
  τ : ℚ
  pos : 0 < τ
  low : τ ≤ 1
  scale : 0 < s
  unit : 0 < w
  tags : ∀ i, tag i < n
  full : ∀ i, i ∈ xs ↔ i ∈ S
  rows : ∀ i ∈ S, r i ≤ R
  nodup : xs.Nodup
  limit : off + xs.length ≤ n
  space : loc 0 n ≤ a
  fits : a+3*n ≤ B
  size : n ≤ B
  high : s ≤ B
  bound : U R h ≤ B

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v d x y l : ℕ} {xs ys zs : List ι} {b c : ι} {P Q : ℕ → Prop}


abbrev Data.Box (D : Data ι B) := Label D.X D.S D.r
abbrev Data.Group (D : Data ι B) := Packet D.X D.S D.r
abbrev Data.Index (D : Data ι B) := D.Box ≃ Fin (Fintype.card D.Box)

structure Fields (D : Data ι B) (m : Mem) : Prop where
  cap : Code D.s (D.τ^18) (m 0)
  scale : m 8 = D.s
  horizon : m 9 = D.h
  tags : m 10 = D.n
  base : m 96 = D.a
  start : ∀ i, Code D.w (D.X.start i) (m (loc 3 (D.tag i)))
  stop : ∀ i, Code D.w (D.X.stop i) (m (loc 4 (D.tag i)))
  weight : ∀ i, Code D.s (D.X.height i) (m (loc 2 (D.tag i)))
  ends : ∀ i, m (loc 4 (D.tag i)) ≤ D.h

structure Input (D : Data ι B) (m : Mem) : Prop extends Fields D m where
  count : m 5 = D.off
  rows : m 52 = D.R+1
  length : m 54 = D.xs.length
  labels : ArrayOf m 27 D.tag D.xs
  values : ∀ i (hi : i < D.xs.length), m (loc 28 i) = D.r D.xs[i]

def work (D : Data ι B) (j : ℕ) :=
  j = 5 ∨ (11 ≤ j ∧ j < 128 ∧ (j < 60 ∨ 65 < j) ∧ j ≠ 96) ∨ (D.a ≤ j ∧ j < B) ∨
    (∃ d i, 9 ≤ d ∧ d ≤ 11 ∧ i ∈ D.S ∧ j = loc d (D.tag i)) ∨
    (∃ d i, 12 ≤ d ∧ d ≤ 14 ∧ D.off ≤ i ∧ i < D.n ∧ j = loc d i) ∨
    (∃ d i, 15 ≤ d ∧ d ≤ 18 ∧ i < D.n ∧ j = loc d i)

structure Record (D : Data ι B) (m : Mem) (C : D.Box) (j : ℕ) : Prop where
  start : Code D.w ((intervals D.X D.S D.r D.pos).start C) (m (loc 12 j))
  stop : Code D.w ((intervals D.X D.S D.r D.pos).stop C) (m (loc 13 j))
  height : Code D.s (D.τ^18) (m (loc 14 j))
  host : ∀ i ∈ C.val, m (loc 9 (D.tag i)) = j

def Placed (D : Data ι B) (m : Mem) (C : D.Box) :=
  ∃ y, Inside D.X ((1+D.τ)*D.τ^18) C.val.toList y ∧
    ∀ i ∈ C.val, 0 < m (loc 10 (D.tag i)) ∧ Code (m (loc 10 (D.tag i))) (y i) (m (loc 11 (D.tag i)))

structure Output (D : Data ι B) (t : Mem) (e : D.Index) : Prop where
  count : t 5 = D.off + Fintype.card D.Box
  records : ∀ C, Record D t C (D.off+(e C).val)
  inside : ∀ C, Placed D t C

open Ordinary Finset Machine.Tiny

theorem room [Fintype ι] [DecidableEq ι] {X : Instance ι} {rs : List ι} {gs : List (List ι)}
    {τ : ℚ} {n s w : ℕ} {tag : ι ↪ ℕ} {ht : 0 < τ}
    {P : Plan X τ univ rs.toFinset (labels gs)} {e : P.Label ≃ Fin (m 5)}
    (h : Catalogue.Output P tag s w ht m e) (hr : rs.Nodup) (hn : ∀ i, tag i < n) :
    m 5 + rs.length ≤ n := by
  have ha := Fintype.card_le_of_surjective P.assigned (Stacking.assigned_surjective P)
  rw [Fintype.card_coe] at ha
  have hb : (univ : Finset ι).card ≤ n := by
    simpa using Fintype.card_le_of_injective (fun i => (⟨tag i,hn i⟩ : Fin n))
      (fun i j he => tag.injective (congrArg Fin.val he))
  rw [h.count,← List.toFinset_card_of_nodup hr]
  exact (Nat.add_le_add_right ha _).trans (by rw [card_sdiff_add_card_eq_card (subset_univ _)];exact hb)

end DSA.RAM.Grouping.AuxCatalogue
