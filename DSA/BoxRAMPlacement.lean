/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMRoot

@[expose] public section

namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

open Box (budget levels)
open Box.Fast (capacity split Invariant SplitSpec)
open Box.Algorithm (Output)
variable {M d : ℕ} {u' v w : Output ℕ} {f' : ℕ → ℕ} {A : Finset ℕ}
variable {T' : Task}

open Box.Algorithm (Works empty sibling combineRows)
variable {F : Task}

open Box.Fast (width rowCount Located groups LocatedCorrect)


open Box (Bands Room hull units active committed loss)
open Box.Fast (auxiliary SingleBand)

theorem reverse_perm (gs : List (List ℕ)) :
    (gs.map List.reverse).flatten.Perm gs.flatten := by
  induction gs with
  | nil => exact List.Perm.refl _
  | cons g gs ih =>
    rw [List.map_cons,List.flatten_cons,List.flatten_cons]
    exact (List.reverse_perm g).append ih

theorem reverse_units (X : Instance ℕ) (t : ℚ) (gs : List (List ℕ)) :
    units (hull X t) (gs.map List.reverse) = units (hull X t) gs := by
  have he : (hull X t) ∘ List.reverse = hull X t := by
    funext g
    rw [Bool.eq_iff_iff,Function.comp_apply,Box.hull_iff,Box.hull_iff]
    simp
  rw [units,List.filter_map,he,List.length_map,units]

theorem reverse_bands {gs : List (List ℕ)} (h : Bands X b f' xs gs) :
    Bands X b f' xs (gs.map List.reverse) := by
  refine ⟨(reverse_perm gs).trans h.perm,?_,?_⟩
  · intro l hl
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hl
    simpa [Room] using h.room g hg
  · intro t k ht
    rw [reverse_units]
    exact h.count _ _ ht

theorem reverse_single {gs : List (List ℕ)} (h : SingleBand b f' gs) :
    SingleBand b f' (gs.map List.reverse) := by
  intro l hl
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hl
  exact fun i hi j hj => h g hg i (List.mem_reverse.mp hi) j (List.mem_reverse.mp hj)

theorem Solution.correct (h : Solution b s X xs v) : Box.Correct X b s xs v.1 := by
  have hp := (Box.byStart X).perm xs
  have hv := h.valid.1
  refine ⟨hv.perm.trans hp,hv.sized,?_⟩
  intro t
  rw [← Box.units_perm _ hp]
  exact hv.load t

theorem Solution.bound (h : Solution b s X xs v) (hy : ys.Perm v.1.residual) :
    ∀ i ∈ ys, v.2 i < rowCount b s xs.length :=
  fun i hi => h.rows i (Finset.mem_union_right _ (List.mem_toFinset.mpr (hy.mem_iff.mp hi)))

theorem Solution.low (h : Solution b s X xs v) (hy : ys.Perm v.1.residual) :
    Box.Low X (budget (b*s*s)) ys.toFinset v.2 := by
  rw [Scope.finset_perm hy]
  have hv : Box.Low X (budget (b*s*s)) (∅ ∪ v.1.residual.toFinset) v.2 := h.valid.2.1
  simpa using hv

def placed (X : Instance ℕ) (b s : ℕ) (xs ys : List ℕ) (v : Output ℕ) :=
  auxiliaryGroups X b v.2 (rowCount b s xs.length) ys ++ ordinary v.1.ordinary

theorem placement (h : Solution b s X xs v) (hy : ys.Perm v.1.residual) (hb : 0 < b) :
    let ps := placed X b s xs ys v
    Box.UnitBoxes X b s xs (groups ps) ∧ LocatedCorrect X b ps := by
  let g := v.1
  let c := v.2
  let aux := auxiliary X b c (rowCount b s xs.length) ys
  have hc := h.low hy
  have hg := h.correct
  obtain ⟨ha,hband,hload⟩ := Box.Fast.auxiliary_spec hc hb (h.bound hy)
  have he : placed X b s xs ys v =
      Box.Fast.placements b c (aux.map List.reverse) g.ordinary := by
    simp [placed,Box.Fast.placements,auxiliaryGroups,ordinary,g,c,aux,Function.comp_def]
  dsimp only
  rw [he,Box.Fast.groups_eq]
  have hr := reverse_bands ha
  refine ⟨⟨?_,?_,?_⟩,Box.Fast.placements_correct hb hr (reverse_single hband) hc hg.sized⟩
  · rw [List.flatten_append]
    exact ((hr.perm.trans hy).append_right _).trans hg.perm
  · intro l hl
    exact (List.mem_append.mp hl).elim (hr.room l) (fun h => Box.short_room X (hg.sized l h))
  · intro t
    have hu : committed X b t ((aux.map List.reverse) ++ g.ordinary) =
        committed X b t aux + committed X b t g.ordinary := by
      simp only [committed,Box.units_append,Nat.mul_add,reverse_units]
    rw [hu]
    have h₁ := hg.load t
    have h₂ := Nat.mul_le_mul_left s (hload t)
    rw [Box.units_perm _ hy] at h₂
    unfold loss
    simp only [Nat.mul_add] at h₁ h₂ ⊢
    dsimp only [aux,g,c] at h₁ h₂ ⊢
    omega

end DSA.RAM.UnitHeap
