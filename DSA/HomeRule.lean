/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.HomeCompatibility
public import DSA.ReserveOpenSpace

@[expose] public section

/-!
# The three rules at the home envelope

Only the cell indices on the envelope are needed to make the decision.
The same decision works at every slot with that restriction of the grid.
-/

namespace DSA.Parameters.Trial
open Address Reserve Scales Time Finset

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {y : ι → ℚ} {t : ℚ} {a b : T.State y}
    {i : ι} {q : Ranked ι} {j : Fin D} {u : Choice D}

def coarsest (T : Trial X D H) (y : ι → ℚ) (a : T.State y) (i : ι) (j : Fin D) :=
  (∃ x ∈ T.strip y i, (a.value x).index = j) ∧ ∀ x ∈ T.strip y i, j ≤ (a.value x).index

def BandAt (T : Trial X D H) (y : ι → ℚ) (a : T.State y) (i : ι) :=
  ∃ j, T.coarsest y a i j ∧ β (base D) * w (base D) (j.val+1) < T.rounded.height i ∧
    T.rounded.height i < band (base D) (j.val+1)

def failed (T : Trial X D H) (y : ι → ℚ) (a : T.State y) (i : ι) :=
  ∃ c, a.present c ∧ T.Miss y i c

def AtHome (T : Trial X D H) (y : ι → ℚ) (a : T.State y) (i : ι) : Choice D → Prop
  | .inr u => T.Private y a i u
  | .inl (some c) => T.rounded.height i ≤ β (base D) * cellWidth c ∧
      a.present c ∧ T.strip y i ⊆ (T.mesh y).fiber c.1.val c.2.val
  | .inl none => T.failed y a i ∨ T.BandAt y a i

theorem Witness.nonempty_strip (h : T.Witness y) (i : ι) : (T.strip y i).Nonempty := by
  by_contra ht
  have hh := h.width i
  rw [not_nonempty_iff_eq_empty.mp ht,Demand.width,sum_empty] at hh
  exact (T.envelopes.pos i).ne hh

theorem Witness.choose_home (h : T.Witness y) (i : ι) (a : T.State y) :
    ∃ u, T.AtHome y a i u := by
  obtain ⟨x,hx,hmin⟩ := exists_min_image (T.strip y i) (fun x => (a.value x).index)
    (h.nonempty_strip i)
  let j := (a.value x).index
  by_cases h₁ : band (base D) (j.val+1) ≤ T.rounded.height i
  · obtain ⟨v,hv⟩ := reserve T.large (show j.val+1 ≤ D+1 by omega) (h.bottom i) h₁ (h.top i)
    exact ⟨.inr v,j.val+1,hv,fun z hz => Nat.succ_le_succ (hmin z hz)⟩
  let c := a.current x
  have hc : a.present c := ⟨x,rfl⟩
  by_cases h₂ : T.rounded.height i ≤ β (base D) * cellWidth c
  · by_cases hf : T.strip y i ⊆ (T.mesh y).fiber c.1.val c.2.val
    · exact ⟨.inl (some c),h₂,hc,hf⟩
    exact ⟨.inl none,Or.inl ⟨c,hc,⟨x,hx,a.mem_current x⟩,hf,h₂⟩⟩
  exact ⟨.inl none,Or.inr ⟨j,⟨⟨x,hx,rfl⟩,hmin⟩,not_le.mp h₂,not_le.mp h₁⟩⟩

theorem AtHome.eligible (hh : T.AtHome y a i u) (hi : i ∈ T.root.jobs) :
    legal (T.rounded.height i) u := by
  rcases u with (_|c)|v
  · exact (T.flexible i).mp hi
  · exact hh.1
  obtain ⟨_,hv,_⟩ := hh
  exact hv.eligible

def Agrees (T : Trial X D H) (y : ι → ℚ) (i : ι) (a b : T.State y) :=
  ∀ x ∈ T.strip y i, (a.value x).index = (b.value x).index

theorem Agrees.current (he : T.Agrees y i a b) {x : T.Atom y} (hx : x ∈ T.strip y i) :
    a.current x = b.current x := by rw [Mesh.State.current,Mesh.State.current,he x hx]

theorem Agrees.present (he : T.Agrees y i a b) {c : Cell D} (hc : a.present c)
    {x : T.Atom y} (hx : x ∈ T.strip y i) (hc' : x ∈ (T.mesh y).fiber c.1.val c.2.val) :
    b.present c := ⟨x,(he.current hx).symm.trans (Mesh.State.eq_current hc hc')⟩

theorem Witness.stable (h : T.Witness y) (he : T.Agrees y i a b) (hu : T.AtHome y a i u) :
    T.AtHome y b i u := by
  rcases u with (_|c)|v
  · rcases hu with ⟨c,hc,hm⟩ | ⟨j,⟨⟨x,hx,hj⟩,hmin⟩,hl,hr⟩
    · obtain ⟨x,hx,hc'⟩ := hm.meets
      exact Or.inl ⟨c,he.present hc hx hc',hm⟩
    · exact Or.inr ⟨j,⟨⟨x,hx,(he x hx).symm.trans hj⟩,
        fun z hz => (hmin z hz).trans_eq (he z hz)⟩,hl,hr⟩
  · obtain ⟨x,hx⟩ := h.nonempty_strip i
    exact ⟨hu.1,he.present hu.2.1 hx (hu.2.2 hx),hu.2.2⟩
  obtain ⟨j,hj,hmin⟩ := hu
  exact ⟨j,hj,fun x hx => by rw [← he.current hx]; exact hmin x hx⟩

end DSA.Parameters.Trial
