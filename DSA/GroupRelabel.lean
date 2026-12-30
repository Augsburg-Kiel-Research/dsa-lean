/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupHeader

@[expose] public section

namespace DSA.RAM.Grouping.Bridge
open Exact Exact.Term AuxCatalogue
open scoped DSA.RAM.Block

variable {B a b k l d i j y x q w : ℕ} {m n t v : Mem} {I : Words}
    {ι : Type} {D : AuxCatalogue.Data ι B} {p : D.Group} {xs : List ι}

open UnitHeap.Multi
variable {c : Cmd}


/-- The box uses consecutive local labels. Outside the represented range
use the first member, so that the instance is valid on all naturals. -/
def old (p : D.Group) (i : ℕ) := p.members[i]?.getD (p.members.head p.ne)

theorem old_get (hi : i < p.members.length) : old p i = p.members[i] := by
  simp [old,List.getElem?_eq_getElem hi]

theorem old_mem (p : D.Group) (i : ℕ) : old p i ∈ p.members := by
  by_cases hi : i < p.members.length
  · rw [old_get hi];exact List.getElem_mem hi
  simp only [old,List.getElem?_eq_none (not_lt.mp hi),Option.getD_none]
  exact List.head_mem _

theorem old_all (p : D.Group) :
    (List.range p.members.length).map (old p) = p.members := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_map,List.getElem_range,old_get hj]

def valAt (p : D.Group) (m : Mem) (d i : ℕ) := m (loc d (D.tag (old p i)))

theorem fields_eq (p : D.Group) (m : Mem) (d : ℕ) :
    UnitHeap.fields p.members.length (valAt p m d) = values D p.members m d := by
  unfold UnitHeap.fields values
  conv_rhs => rw [← old_all p,List.map_map]
  rfl

def ranked (p : D.Group) : Instance ℕ where
  start i := (D.w:ℚ) * D.X.start (old p i)
  stop i := (D.w:ℚ) * D.X.stop (old p i)
  height i := D.X.height (old p i)
  valid i := mul_lt_mul_of_pos_left (D.X.valid _) (by exact_mod_cast D.unit)
  pos i := D.X.pos _

theorem ranked_spec (h : Fields D m) (p : D.Group) :
    Recover.Ranked (ranked p) (valAt p m 3) (valAt p m 4) :=
  ⟨fun _ => h.start _,fun _ => h.stop _⟩

theorem active (p : D.Group) (i : ℕ) (u : ℚ) :
    (ranked p).Active i u ↔ D.X.Active (old p i) (u/D.w) := by
  have hw : (0:ℚ) < D.w := by exact_mod_cast D.unit
  simp only [Instance.Active,ranked,le_div_iff₀ hw,div_lt_iff₀ hw]
  rw [mul_comm (D.w:ℚ),mul_comm (D.w:ℚ)]

theorem meet (p : D.Group) (i j : ℕ) (h : D.X.Meet (old p i) (old p j)) :
    (ranked p).Meet i j := by
  have hw : (0:ℚ) < D.w := by exact_mod_cast D.unit
  exact ⟨mul_lt_mul_of_pos_left h.1 hw,mul_lt_mul_of_pos_left h.2 hw⟩

theorem live (p : D.Group) (u : ℚ) :
    Box.amount (ranked p) (List.range p.members.length) u =
      Box.amount D.X p.label.val.toList (u/D.w) := by
  let f (i : ι) := if D.X.Active i (u/D.w) then D.X.height i else 0
  trans (p.members.map f).sum
  · conv_rhs => rw [← old_all p,List.map_map]
    unfold Box.amount
    congr 1
    apply List.map_congr_left
    intro i hi
    simp only [f,Function.comp_apply,active]
    rfl
  · exact (p.perm.map f).sum_eq

end DSA.RAM.Grouping.Bridge
