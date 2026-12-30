/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxState

@[expose] public section

namespace DSA.RAM.Grouping.AuxCatalogue
open Exact Exact.Term
open scoped DSA.RAM.Block
open Box Box.Auxiliary

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v d x y l : ℕ} {xs ys zs : List ι} {b c : ι} {P Q : ℕ → Prop}


def Fresh (B : ℕ) (m : Mem) := ∀ j, B ≤ j → m j = 0

def Slice (D : Data ι B) (m : Mem) (i : ℕ) (xs : List ι) :=
  ∀ j (hj : j < xs.length), m (loc 15 (i+j)) = D.tag xs[j]

def side (j : ℕ) := 20 ≤ j ∧ j < 128 ∧ (j < 60 ∨ 65 < j) ∧ j ≠ 96

def footprint (D : Data ι B) (C : D.Box) (j : ℕ) :=
  side j ∨ (D.a ≤ j ∧ j < B) ∨ ∃ d i, (d = 10 ∨ d = 11) ∧ i ∈ C.val ∧ j = loc d (D.tag i)

/-- The boxing command may pick its own scaling of the offset of each
member. It receives the slice origin and length in registers 16 and 17,
and finds the global parameter in register 64. -/
def Serves (D : Data ι B) (I : Words) (q rate : ℕ) (cmd : Cmd) :=
  ∀ (p : D.Group) (t : Mem) (lo : ℕ), Fields D t → Small B t → Fresh B t → t 64 = q → t 65 = B →
    lo + p.members.length ≤ D.xs.length → t 16 = lo → t 17 = p.members.length →
    Slice D t lo p.members →
    ∃ u, Runs B I cmd t u (rate*p.members.length) ∧
      Area (footprint D p.label) t u ∧ Placed D u p.label

theorem Fresh.keep (h : Fresh B m) (g : Area (work D) m t) : Fresh B t :=
  fun j hj => (g _ (work.after D hj)).trans (h j hj)

theorem footprint.main {C : D.Box} (h : Area (footprint D C) m t) : Area (work D) m t := by
  apply Area.mono h
  rintro j (h|h|⟨d,i,hd,hi,rfl⟩)
  · unfold side at h
    exact .inr (.inl (by omega))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl ⟨_,i,by omega,by omega,(component_of C.property hi).1,rfl⟩)))

end DSA.RAM.Grouping.AuxCatalogue
