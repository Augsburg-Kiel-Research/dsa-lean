/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinParity
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# Signed faces

An elementary mod-two cochain on the signed faces of the cross
polytope. On each nonempty face its two antipodal values sum to
the coboundary. This proof uses finite sums only.
-/

namespace DSA.Join.Tucker
open Finset

abbrev Vertex := ℕ × Bool
abbrev Face := Finset Vertex

def opp (v : Vertex) : Vertex := (v.1,!v.2)
def rev (S : Face) := S.image opp
def Valid (S : Face) : Prop := ∀ v ∈ S, opp v ∉ S
def Within (S : Face) (n : ℕ) := ∀ v ∈ S, v.1 < n

@[simp] theorem opp_opp (v : Vertex) : opp (opp v) = v := by simp [opp]
theorem opp_inj : Function.Injective opp := Function.LeftInverse.injective opp_opp
@[simp] theorem mem_rev {v : Vertex} {S : Face} : v ∈ rev S ↔ opp v ∈ S := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    simpa
  · intro h
    exact mem_image.mpr ⟨opp v,h,opp_opp v⟩

@[simp] theorem rev_rev (S : Face) : rev (rev S) = S := by ext; simp
@[simp] theorem rev_card (S : Face) : (rev S).card = S.card := card_image_of_injective _ opp_inj
theorem rev_inj : Function.Injective rev := Function.LeftInverse.injective rev_rev
theorem rev_sub {S T : Face} (h : S ⊆ T) : rev S ⊆ rev T := image_mono _ h
theorem rev_erase (S : Face) (v : Vertex) :
    rev (S.erase v) = (rev S).erase (opp v) := image_erase opp_inj _ _
theorem rev_insert (S : Face) (v : Vertex) :
    rev (insert v S) = insert (opp v) (rev S) := image_insert _ _ _
theorem Valid.subset {S T : Face} (hs : Valid S) (h : T ⊆ S) : Valid T :=
  fun x hx ht => hs x (h hx) (h ht)
theorem Within.subset {S T : Face} {n : ℕ} (hs : Within S n) (h : T ⊆ S) : Within T n :=
  fun x hx => hs x (h hx)
theorem Valid.reverse {S : Face} (hs : Valid S) : Valid (rev S) :=
  fun x hx ht => hs (opp x) (mem_rev.mp hx) (mem_rev.mp ht)
theorem Within.reverse {S : Face} {n : ℕ} (hs : Within S n) : Within (rev S) n :=
  fun v hv => hs (opp v) (mem_rev.mp hv)
theorem Valid.same {S : Face} (hs : Valid S) {x y : Vertex} (hx : x ∈ S) (hy : y ∈ S)
    (he : x.1 = y.1) : x = y := by
  by_contra hn
  have h : opp x = y := by
    rcases x with ⟨i,b⟩
    rcases y with ⟨j,c⟩
    cases b <;> cases c <;> simp [opp] at he hn ⊢ <;> tauto
  exact hs x hx (h.symm ▸ hy)

theorem Valid.bound {S : Face} {n : ℕ} (hs : Valid S) (hw : Within S n) : S.card ≤ n := by
  rw [← card_range n]
  exact card_le_card_of_injOn Prod.fst (fun x hx => mem_range.mpr (hw x hx))
    (fun _ hx _ hy he => hs.same hx hy he)

noncomputable def head (S : Face) : Vertex := if _h : S.Nonempty then
  (S.exists_min_image Prod.fst _h).choose else (0,false)

theorem first {S : Face} (hs : S.Nonempty) :
    head S ∈ S ∧ ∀ x ∈ S, (head S).1 ≤ x.1 := by
  rw [head,dite_eq_left hs]
  exact (S.exists_min_image Prod.fst hs).choose_spec

theorem rev_nonempty {S : Face} (hs : S.Nonempty) : (rev S).Nonempty := hs.image _

theorem head_rev {S : Face} (hs : S.Nonempty) (hv : Valid S) :
    head (rev S) = opp (head S) := by
  have ha := first (rev_nonempty hs)
  have hb := first hs
  have hh : opp (head S) ∈ rev S := mem_image_of_mem _ hb.1
  apply hv.reverse.same ha.1 hh
  exact le_antisymm (ha.2 _ hh) (hb.2 (opp _) (mem_rev.mp ha.1))

noncomputable def phi (S : Face) : Bit :=
  if _h : S.Nonempty then
    if (head S).2 then ∑ x ∈ S.attach, phi (S.erase x.val) else 0
  else 1
termination_by S.card
decreasing_by exact card_erase_lt_of_mem x.property

@[simp] theorem phi_empty : phi ∅ = 1 := by rw [phi]; simp

theorem step {S : Face} (hs : S.Nonempty) :
    phi S = if (head S).2 then delta phi S else 0 := by
  rw [phi,dite_eq_left hs]
  simp only [delta,sum_attach _ (fun x => phi (S.erase x))]

theorem symmetry (S : Face) (hv : Valid S) (hs : S.Nonempty) :
    phi S + phi (rev S) = delta phi S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have he : delta phi (rev S) = delta phi S := by
      by_cases h : S.card = 1
      · obtain ⟨x,rfl⟩ := card_eq_one.mp h
        simp [rev,delta]
      · have hb : delta phi S + delta phi (rev S) = 0 := by
          rw [delta,delta,rev,sum_image opp_inj.injOn,← sum_add_distrib]
          refine Eq.trans ?_ (square_zero phi S)
          refine sum_congr rfl fun x hx => ?_
          change phi _ + phi ((rev S).erase (opp x)) = _
          rw [← rev_erase]
          exact ih _ (erase_ssubset hx) (hv.subset (erase_subset _ _))
            (card_pos.mp (by have := card_erase_add_one hx; omega))
        exact add_left_cancel (hb.trans (twice _).symm)
    rw [step hs,step (rev_nonempty hs),head_rev hs hv,he]
    simp only [opp]
    rcases Bool.eq_false_or_eq_true (head S).2 with h|h <;> simp [h]

end DSA.Join.Tucker
