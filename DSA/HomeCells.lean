/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveTrialRelease
public import DSA.Periods

@[expose] public section

/-!
# The cells of a fixed comparison state

An envelope meeting a cell without fitting in it must contain one of the
two extreme atoms of that cell. At any slot each extreme atom can be
charged only once, including at a change of grid.
-/

namespace DSA.Reserve.Mesh
open Finset Address
variable {D : ℕ} {M : Mesh D} (a : M.State) {c e : Cell D} {x : M.Atom}

def State.current (x : M.Atom) := M.destination x (a.value x).index
def State.present (c : Cell D) := ∃ x, a.current x = c

theorem State.mem_current (x : M.Atom) :
    x ∈ M.fiber (a.current x).1.val (a.current x).2.val :=
  M.mem_fiber.mpr rfl

variable {a}
theorem State.eq_current (hc : a.present c) (hx : x ∈ M.fiber c.1.val c.2.val) :
    a.current x = c := by
  obtain ⟨y,rfl⟩ := hc
  have he : M.index ((a.value y).index.val+1) y =
      M.index ((a.value y).index.val+1) x := (M.mem_fiber.mp hx).symm
  exact M.destination_iff.mpr ⟨congrArg (fun i : Fin D => i.val+1) (a.whole he),hx⟩

theorem State.present_disjoint (hc : a.present c) (he : a.present e) (hne : c ≠ e) :
    Disjoint (M.fiber c.1.val c.2.val) (M.fiber e.1.val e.2.val) :=
  disjoint_left.mpr fun _ hx hy => hne ((State.eq_current hc hx).symm.trans (State.eq_current he hy))

theorem State.sum_cells (C : Finset (Cell D)) (hc : ∀ c ∈ C, a.present c) :
    ∑ c ∈ C, cellWidth c ≤ 1 := by
  let f (c : Cell D) := M.fiber c.1.val c.2.val
  have hd : Set.PairwiseDisjoint (↑C) f :=
    fun c hc' e he' => State.present_disjoint (hc c hc') (hc e he')
  calc
    _ = ∑ c ∈ C, ∑ x ∈ f c, M.mass x := sum_congr rfl fun c _ => (M.fiber_width c).symm
    _ = ∑ x ∈ C.biUnion f, M.mass x := (sum_biUnion hd).symm
    _ ≤ ∑ x, M.mass x := sum_le_univ_sum_of_nonneg fun x => (M.mass_pos x).le
    _ = 1 := M.total

theorem touches_end {A B : Finset M.Atom} (ha : Reserve.interval A)
    (hb : Reserve.interval B) (h : B.Nonempty) (hx : x ∈ A) (hy : x ∈ B)
    (he : ¬ A ⊆ B) : B.min' h ∈ A ∨ B.max' h ∈ A := by
  obtain ⟨y,hy',hn⟩ := not_subset.mp he
  rcases le_total y (B.min' h) with h₁ | h₁
  · exact Or.inl (ha hy' hx h₁ (B.min'_le x hy))
  rcases le_total (B.max' h) y with h₂ | h₂
  · exact Or.inr (ha hx hy' (B.le_max' x hy) h₂)
  exact (hn (hb (B.min'_mem h) (B.max'_mem h) h₁ h₂)).elim

end DSA.Reserve.Mesh

namespace DSA.Parameters.Trial
open Address Reserve Scales Time Finset

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {y : ι → ℚ} {t : ℚ} {a : T.State y}

structure Miss (T : Trial X D H) (y : ι → ℚ) (i : ι) (c : Cell D) : Prop where
  meets : ∃ x ∈ T.strip y i, x ∈ (T.mesh y).fiber c.1.val c.2.val
  fails : ¬ T.strip y i ⊆ (T.mesh y).fiber c.1.val c.2.val
  tiny : T.rounded.height i ≤ β (base D) * cellWidth c

theorem Witness.misses (h : T.Witness y) {Q : Finset (Ranked ι)}
    (hq : Q ⊆ T.rankedAt T.root t) {c : Cell D}
    (hm : ∀ q ∈ Q, T.Miss y q.label c) : Q.card ≤ 2 := by
  classical
  by_cases hn : Q.Nonempty
  · let B := (T.mesh y).fiber c.1.val c.2.val
    obtain ⟨q,hq'⟩ := hn
    obtain ⟨x,_,hx⟩ := (hm q hq').meets
    have hb : B.Nonempty := ⟨x,hx⟩
    have hbi : Reserve.interval B := by
      unfold B
      rw [(T.mesh y).fiber_eq]
      exact (T.mesh y).convex_segment _ _
    let endpt (q : Ranked ι) :=
      if B.min' hb ∈ T.strip y q.label then B.min' hb else B.max' hb
    have within (q : Ranked ι) (hh : q ∈ Q) : endpt q ∈ T.strip y q.label := by
      obtain ⟨x,hx,hy⟩ := (hm q hh).meets
      have hh' := Mesh.touches_end (M := T.mesh y) (T.strip_interval y q.label) hbi hb hx hy (hm q hh).fails
      unfold endpt
      split
      · assumption
      · exact hh'.resolve_left (by assumption)
    refine le_trans (card_le_card_of_injOn endpt (t := {B.min' hb,B.max' hb}) ?_ ?_) card_le_two
    · intro r _
      unfold endpt
      split <;> simp
    · intro r hr s hs he
      by_contra hn
      have hh := within r hr
      rw [he] at hh
      exact disjoint_left.mp (h.ranked_apart (hq hr) (hq hs) hn) hh (within s hs)
  · simp [not_nonempty_iff_eq_empty.mp hn]

theorem Witness.miss_loss (h : T.Witness y) (Q : Finset (Ranked ι))
    (hq : Q ⊆ T.rankedAt T.root t)
    (hm : ∀ q ∈ Q, ∃ c, a.present c ∧ T.Miss y q.label c) :
    ∑ q ∈ Q, T.rounded.height q.label ≤ 2 * β (base D) := by
  classical
  let f (q : Ranked ι) := if hq : q ∈ Q then (hm q hq).choose else
    (⟨0,⟨0,count_pos (base_pos T.large) 0⟩⟩ : Cell D)
  have spec (q : Ranked ι) (hh : q ∈ Q) : a.present (f q) ∧ T.Miss y q.label (f q) := by
    simp only [f,dite_eq_left hh]
    exact (hm q hh).choose_spec
  have hc : ∀ c ∈ Q.image f, a.present c := by
    intro c he
    obtain ⟨q,hh,rfl⟩ := mem_image.mp he
    exact (spec _ hh).1
  have hp : 0 ≤ β (base D) := by unfold β; positivity
  rw [← sum_fiberwise_of_maps_to (fun q hq => mem_image_of_mem f hq : ∀ q ∈ Q, f q ∈ Q.image f)]
  calc
    _ ≤ ∑ c ∈ Q.image f, 2 * β (base D) * cellWidth c := by
      refine sum_le_sum fun c _ => ?_
      let P := Q.filter fun q => f q = c
      have hs : ∀ q ∈ P, T.Miss y q.label c := fun q hq =>
        (mem_filter.mp hq).2 ▸ (spec q (mem_filter.mp hq).1).2
      have h₂ : (P.card : ℚ) ≤ 2 := by
        exact_mod_cast h.misses ((filter_subset _ _).trans hq) hs
      apply (sum_le_sum fun q hq => (hs q hq).tiny).trans
      rw [sum_const,nsmul_eq_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_right h₂ (mul_nonneg hp (cell_pos T.large c).le)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (by positivity) (Mesh.State.sum_cells _ hc)

end DSA.Parameters.Trial
