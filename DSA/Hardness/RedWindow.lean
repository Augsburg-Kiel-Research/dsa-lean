/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Line

@[expose] public section

/-!
## Gaps around eligible red requests

For every marked red position with both sides available, consecutive
positions or protected strip ends determine a gap. These facts apply
both before a division and when the final red requests depart.
-/

namespace DSA.Hardness.Spacing.Line.Mark
open Finset
open Trimming (redTests mem_redTests)

variable {H w N a : ℕ} {s : Line H w} (d : s.Mark N)

def redLo (p : ℕ) := if p = 0 then 0 else d.x (p-1)+w

def redHi (p : ℕ) := if p = N-1 then H else d.x (p+1)

theorem red_bounds (p : ℕ) (hp : p ∈ redTests d.kept N) :
    d.redLo p ≤ d.x p ∧ d.x p + w ≤ d.redHi p := by
  obtain ⟨h, _, hl, hr⟩ := mem_redTests hp
  constructor
  · unfold redLo
    split
    · exact Nat.zero_le _
    · rename_i hne
      have he : p-1+1 = p := by omega
      have hn := d.adj (p-1) (hl.resolve_left hne) (he.symm ▸ h)
      rw [he] at hn
      exact hn.1
  · unfold redHi
    split
    · exact s.top _ (d.mem h)
    · rename_i hne
      exact (d.adj p h (hr.resolve_left hne)).1

/-- All other requests lie wholly outside the gap, including the two
neighbors defining it. -/
theorem red_outside (p : ℕ) (hp : p ∈ redTests d.kept N)
    (z : ℕ) (hz : z ∈ s.all) (hne : z ≠ d.x p) :
    z+w ≤ d.redLo p ∨ d.redHi p ≤ z := by
  obtain ⟨h, _, hl, hr⟩ := mem_redTests hp
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    unfold redLo
    split
    · subst p
      exact (hlt.not_ge (d.left h z hz)).elim
    · rename_i hzero
      have he : p-1+1 = p := by omega
      have hn := d.adj (p-1) (hl.resolve_left hzero) (he.symm ▸ h)
      rw [he] at hn
      exact Nat.add_le_add_right ((hn.2 z hz).resolve_right hlt.not_ge) w
  · right
    unfold redHi
    split
    · rename_i he
      rw [he] at hgt h
      exact (hgt.not_ge (d.right h z hz)).elim
    · rename_i hlast
      exact ((d.adj p h (hr.resolve_left hlast)).2 z hz).resolve_left hgt.not_ge

theorem red_single (p : ℕ) (hp : p ∈ redTests d.kept N) :
    s.all.filter (fun z => d.redLo p ≤ z ∧ z < d.redHi p) = {d.x p} := by
  ext z
  rw [mem_filter, mem_singleton]
  have hw := s.pos
  constructor
  · rintro ⟨hz, hl, hr⟩
    by_contra hne
    have := d.red_outside p hp z hz hne
    omega
  · rintro rfl
    have := d.red_bounds p hp
    exact ⟨d.mem (mem_redTests hp).1, by omega⟩

theorem red_left (p : ℕ) (hp : p ∈ redTests d.kept N) :
    d.redLo p = 0 ∨ ∃ z ∈ s.blue, z+w = d.redLo p := by
  obtain ⟨_, he, hl, _⟩ := mem_redTests hp
  unfold redLo
  split
  · exact .inl rfl
  · rename_i hne
    exact .inr ⟨_, d.blue (p-1) (hl.resolve_left hne) (by omega), rfl⟩

theorem red_right (p : ℕ) (hp : p ∈ redTests d.kept N) :
    d.redHi p = H ∨ d.redHi p ∈ s.blue := by
  obtain ⟨_, he, _, hr⟩ := mem_redTests hp
  unfold redHi
  split
  · exact .inl rfl
  · rename_i hne
    exact .inr (d.blue (p+1) (hr.resolve_left hne) (by omega))

theorem red_top (p : ℕ) (hp : p ∈ redTests d.kept N) : d.redHi p ≤ H := by
  rcases d.red_right p hp with h | h
  · exact h.le
  · have := s.top _ (mem_union_right s.red h)
    omega

theorem red_clear (p : ℕ) (hp : p ∈ redTests d.kept N) (z : ℕ) (hz : z ∈ s.blue) :
    z+w ≤ d.redLo p ∨ d.redHi p ≤ z := by
  obtain ⟨hk, he, _⟩ := mem_redTests hp
  apply d.red_outside p hp z (mem_union_right _ hz)
  intro h
  exact disjoint_left.mp s.colors (d.red p hk he) (h ▸ hz)

/-- Distinct eligible red positions give distinct disjoint gaps. -/
theorem red_disjoint (p q : ℕ) (hp : p ∈ redTests d.kept N)
    (hq : q ∈ redTests d.kept N) (hne : p ≠ q) :
    d.redHi p ≤ d.redLo q ∨ d.redHi q ≤ d.redLo p := by
  have hw := s.pos
  have hp' := (mem_redTests hp).1
  have hq' := (mem_redTests hq).1
  have hn := d.inj.ne hp' hq' hne
  have ordered (i j : ℕ) (hi : i ∈ redTests d.kept N) (hj : j ∈ redTests d.kept N)
      (hlt : d.x i < d.x j) : d.redHi i ≤ d.redLo j := by
    have := d.red_bounds i hi
    have := d.red_bounds j hj
    have hx := d.red_outside i hi _ (d.mem (mem_redTests hj).1) hlt.ne'
    rcases d.red_right i hi with he | hb
    · have := d.red_top j hj
      omega
    · have := d.red_clear j hj _ hb
      omega
  rcases lt_or_gt_of_ne hn with h | h
  · exact .inl (ordered p q hp hq h)
  · exact .inr (ordered q p hq hp h)

section Phase
variable {s : Line H (21*a)} (d : s.Mark N) (r : Phase H a (21*a))

/-- The gap around a red parent satisfies all the local phase conditions. -/
theorem red_window (red : r.rows .parent = s.red) (blue : r.walls = s.blue)
    (_hN : N%2 = 1) (p : ℕ) (hp : p ∈ redTests d.kept N) :
    r.Window (d.redLo p) (d.redHi p) (d.x p) := by
  -- Oddness matters for blue eligibility. The red gap needs no parity assumption on N.
  refine ⟨d.red_top p hp, ?_, ?_, ?_, ?_⟩
  · rw [blue]
    exact d.red_left p hp
  · rw [blue]
    exact d.red_right p hp
  · rw [blue]
    exact d.red_clear p hp
  · unfold Phase.localRows
    rw [red]
    ext z
    rw [mem_filter, mem_singleton]
    have hz := d.red_single p hp
    constructor
    · rintro ⟨hr, hinside⟩
      have he : z ∈ s.all.filter (fun z => d.redLo p ≤ z ∧ z < d.redHi p) :=
        mem_filter.mpr ⟨mem_union_left _ hr, hinside⟩
      rwa [hz, mem_singleton] at he
    · rintro rfl
      obtain ⟨hk, he, _⟩ := mem_redTests hp
      have := d.red_bounds p hp
      have := s.pos
      exact ⟨d.red p hk he, by omega⟩

end Phase
end DSA.Hardness.Spacing.Line.Mark
