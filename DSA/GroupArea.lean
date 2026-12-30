/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCutRAM

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}
 {v : Mem} {M x y w c : ℕ} {probe : Cmd} {tag : ι ↪ ℕ} {u : ι} {xs : List ι} {α β p q : ℚ} {b r e f g : ℕ} {ys : List ι}

/-- Locations permitted to change. List passes use cells 41 and 42
for the cursor and the current label. -/
def Area (P : ℕ → Prop) (m n : Mem) := ∀ j, ¬ P j → n j = m j

variable {P Q : ℕ → Prop}

theorem Area.refl (P : ℕ → Prop) (m : Mem) : Area P m m := fun _ _ => rfl

theorem Area.trans (h : Area P m n) (h' : Area P n v) :
    Area P m v := fun j hj => (h' j hj).trans (h j hj)

theorem Area.mono (h : Area P m n) (he : ∀ j, P j → Q j) :
    Area Q m n := fun j hj => h j (fun h => hj (he _ h))

theorem Area.set (h : Area P m n) (x : ℕ) (hi : P i) : Area P m (write n i x) :=
  fun j hj => (write_ne (by rintro rfl;exact hj hi) ..).trans (h j hj)

def stripe (d k j : ℕ) := ∃ i < k, j = loc d i

theorem stripe.reg (h : i < 128) (d k : ℕ) : ¬stripe d k i := by
  rintro ⟨j,_,rfl⟩
  unfold loc at *
  omega

theorem stripe.sep (ha : a < 32) (hd : d < 32) (he : a ≠ d) (i k : ℕ) :
    ¬stripe d k (loc a i) := by
  rintro ⟨j,_,h⟩
  unfold loc at *
  omega

def Pass (d r k j : ℕ) := j = 41 ∨ j = 42 ∨ j = r ∨ stripe d k j

theorem Pass.reg (h : i < 128) (h1 : i ≠ 41) (h2 : i ≠ 42) (hr : i ≠ r) :
    ¬Pass d r k i := fun he => stripe.reg h d k (((he.resolve_left h1).resolve_left h2).resolve_left hr)

theorem Pass.col (ha : a < 32) (hd : d < 32) (he : a ≠ d) (hr : r < 128) (i k : ℕ) :
    ¬Pass d r k (loc a i) := by
  have hh := stripe.sep ha hd he i k
  unfold Pass
  unfold loc at *
  rintro (h|h|h|h) <;> first | exact hh h | omega

/-- Labels from an indexed list in one array column. -/
def ArrayOf (m : Mem) (d : ℕ) (tag : ι ↪ ℕ) (xs : List ι) :=
  ∀ i (hi : i < xs.length), m (loc d i) = tag xs[i]

theorem ArrayOf.keep (h : ArrayOf m d tag xs) (hs : Area P m n)
    (hp : ∀ i < xs.length, ¬P (loc d i)) : ArrayOf n d tag xs :=
  fun j hj => (hs _ (hp j hj)).trans (h j hj)

theorem ArrayOf.set (h : ArrayOf m d tag xs) (hi : i < 128) (x : ℕ) :
    ArrayOf (write m i x) d tag xs :=
  fun j hj => (write_ne (by unfold loc;omega : loc d j ≠ i) ..).trans (h j hj)

theorem ArrayOf.push (h : ArrayOf m d tag xs) (u : ι) :
    ArrayOf (write m (loc d xs.length) (tag u)) d tag (xs ++ [u]) := by
  intro j hj
  by_cases hlt : j < xs.length
  · rw [write_ne (by unfold loc;omega : loc d j ≠ loc d xs.length),List.getElem_append_left hlt]
    exact h j hlt
  · have he : j = xs.length := by simp at hj;omega
    subst j
    rw [write_eq,List.getElem_append_right le_rfl]
    simp

end DSA.RAM.Grouping
