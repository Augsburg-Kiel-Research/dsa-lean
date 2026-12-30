/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.HomeCells

@[expose] public section

/-!
# Compatibility of home and transferred choices

If an aligned reservation meets a used cell, their intersection contains
a mesh point. That point is in the envelope of the reservation. Hence
this cell is at least as fine as the reservation grid and would have to
lie entirely in the envelope. A single supporting point outside the
envelope rules this out.
-/

namespace DSA.Reserve.Mesh
open Address Parameters Finset
variable {D : ℕ} (M : Mesh D) {l r b t : ℚ}

theorem point_at (h : M.exactAt l) (hl : l < 1) : ∃ x, M.point x = l := by
  obtain ⟨k,hk⟩ := h
  have hn : (0 : ℚ) < M.n := Nat.cast_pos.mpr M.pos
  have he : k < M.n := by
    rw [← Nat.cast_lt (α := ℚ),← hk]
    exact mul_lt_of_lt_one_left hn hl
  exact ⟨⟨k,he⟩,(div_eq_iff hn.ne').mpr hk.symm⟩

theorem point_both (hl : M.exactAt l) (hb : M.exactAt b)
    (hr : r ≤ 1) (hlr : l < r) (hbt : b < t) (hlt : l < t) (hbr : b < r) :
    ∃ x, x ∈ M.segment l r ∧ x ∈ M.segment b t := by
  have h : M.exactAt (max l b) := by
    rcases max_choice l b with h | h <;> rw [h] <;> assumption
  obtain ⟨x,hx⟩ := M.point_at h ((max_lt hlr hbr).trans_le hr)
  exact ⟨x,M.mem_segment.mpr (hx.symm ▸ (show l ≤ max l b ∧ max l b < r from
      ⟨le_max_left _ _,max_lt hlr hbr⟩)),
    M.mem_segment.mpr (by rw [hx]; exact ⟨le_max_right _ _,max_lt hlt hbt⟩)⟩

theorem exact_bottom (c : Cell D) : M.exactAt (bottom c) := by
  have h : cellWidth c * M.n = M.block c.1.val := M.scale (by omega)
  exact ⟨c.2.val * M.block c.1.val,by rw [bottom,mul_assoc,h,Nat.cast_mul]⟩

theorem exact_cut (u : Cut D) : M.exactAt (cut u) :=
  ⟨u.val * M.block (D+1),by rw [cut,mul_assoc,M.scale le_rfl,Nat.cast_mul]⟩

variable {M} {a : M.State} {c e : Cell D}

theorem State.ok_cells (hc : a.present c) (he : a.present e) :
    ok (D := D) (.inl (some c)) (.inl (some e)) := by
  by_cases h : bottom c + cellWidth c ≤ bottom e
  · exact Or.inl (mul_le_mul_of_nonneg_left h (main_pos D).le)
  by_cases k : bottom e + cellWidth e ≤ bottom c
  · exact Or.inr (Or.inl (mul_le_mul_of_nonneg_left k (main_pos D).le))
  obtain ⟨x,hx,hy⟩ := M.point_both (M.exact_bottom c) (M.exact_bottom e)
    (cell_le M.large c) (lt_add_of_pos_right _ (cell_pos M.large c))
    (lt_add_of_pos_right _ (cell_pos M.large e)) (not_le.mp k) (not_le.mp h)
  rw [← M.fiber_eq] at hx hy
  have heq := (State.eq_current hc hx).symm.trans (State.eq_current he hy)
  exact Or.inr (Or.inr ⟨_,rfl,by rw [heq]⟩)

end DSA.Reserve.Mesh

namespace DSA.Parameters.Trial
open Address Reserve Scales Time Finset

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {y : ι → ℚ} {t : ℚ} {a : T.State y}
    {i : ι} {q r : Ranked ι} {c : Cell D} {u : Fixed D}

def Private (T : Trial X D H) (y : ι → ℚ) (a : T.State y) (i : ι) (u : Fixed D) : Prop :=
  ∃ j, Reserves D j (y i) (T.rounded.height i) u ∧
    ∀ x ∈ T.strip y i, j ≤ (a.current x).1.val

theorem Private.inside (h : T.Private y a i u) :
    ∃ j, Reserves D j (y i) (T.rounded.height i) u := by
  obtain ⟨j,h,_⟩ := h
  exact ⟨j,h⟩

theorem Private.ok_cell (hu : T.Private y a i u) (hc : a.present c)
    {z : T.Atom y} (hz : z ∈ (T.mesh y).fiber c.1.val c.2.val)
    (hn : z ∉ T.strip y i) : ok (D := D) (.inr u) (.inl (some c)) := by
  by_cases h : cut u.2 ≤ bottom c
  · exact Or.inl (mul_le_mul_of_nonneg_left h (main_pos D).le)
  by_cases k : bottom c + cellWidth c ≤ cut u.1
  · exact Or.inr (Or.inl (mul_le_mul_of_nonneg_left k (main_pos D).le))
  obtain ⟨j,hr,hj⟩ := hu
  have ht : cut u.1 < cut u.2 := (lt_add_of_pos_right _ (T.rounded.pos i)).trans_le hr.eligible.2
  obtain ⟨x,hx,hy⟩ := (T.mesh y).point_both ((T.mesh y).exact_cut u.1)
    ((T.mesh y).exact_bottom c) (cut_bounds T.large u.2).2 ht
    (lt_add_of_pos_right _ (cell_pos T.large c)) (not_le.mp k) (not_le.mp h)
  rw [← (T.mesh y).fiber_eq] at hy
  obtain ⟨hl,hh⟩ := (T.mesh y).mem_segment.mp hx
  have hj' := hj x ((T.mem_strip y).mpr ⟨hr.left.trans hl,hh.trans_le hr.right⟩)
  rw [Mesh.State.eq_current hc hy] at hj'
  obtain ⟨lo,hi⟩ := covers T.large hr.lower_grid hr.upper_grid c hj' (not_le.mp k) (not_le.mp h)
  rw [(T.mesh y).fiber_eq] at hz
  obtain ⟨hzl,hzh⟩ := (T.mesh y).mem_segment.mp hz
  exact (hn ((T.mem_strip y).mpr ⟨hr.left.trans (lo.trans hzl),
    hzh.trans_le (hi.trans hr.right)⟩)).elim

theorem Witness.compatible (h : T.Witness y) {Q : Finset (Ranked ι)}
    (hq : Q ⊆ T.rankedAt T.root t) {g : Ranked ι → Choice D}
    (fix : ∀ q ∈ Q, ∀ u, g q = .inr u → T.Private y a q.label u)
    (share : ∀ q ∈ Q, ∀ c, g q = .inl (some c) → a.present c ∧
      ∃ z ∈ (T.mesh y).fiber c.1.val c.2.val,
        ∀ r ∈ Q, r ≠ q → ∀ u, g r = .inr u → z ∉ T.strip y r.label)
    (h₁ : q ∈ Q) (h₂ : r ∈ Q) (hne : q ≠ r) : ok (g q) (g r) := by
  rcases eq : g q with (_|c)|u
  · exact ok_out T.large _
  · obtain ⟨hc,z,hz,hn⟩ := share q h₁ c eq
    rcases er : g r with (_|e)|v
    · exact ok_symm (ok_out T.large _)
    · exact Mesh.State.ok_cells hc (share r h₂ e er).1
    · exact ok_symm ((fix r h₂ v er).ok_cell hc hz (hn r h₂ hne.symm v er))
  · have hu := fix q h₁ u eq
    rcases er : g r with (_|e)|v
    · exact ok_symm (ok_out T.large _)
    · obtain ⟨he,z,hz,hn⟩ := share r h₂ e er
      exact hu.ok_cell he hz (hn q h₁ hne u eq)
    · obtain ⟨_,hu⟩ := hu.inside
      obtain ⟨_,hv⟩ := (fix r h₂ v er).inside
      rcases h.disjoint (hq h₁) (hq h₂) hne with hl | hr
      · exact Or.inl (mul_le_mul_of_nonneg_left (hu.right.trans (hl.trans hv.left)) (main_pos D).le)
      · exact Or.inr (Or.inl (mul_le_mul_of_nonneg_left
          (hv.right.trans (hr.trans hu.left)) (main_pos D).le))

end DSA.Parameters.Trial
