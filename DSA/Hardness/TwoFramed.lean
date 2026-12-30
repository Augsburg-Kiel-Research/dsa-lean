/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Framed
public import DSA.Hardness.TwoCompilePeak
public import DSA.Hardness.TwoRead

@[expose] public section

/-!
# Full rooms in a two-height test strip

In a globally full slot the packed jobs use mw cells. After removing
the separating jobs there are only mw+D cells. Every selected room
that is not full accounts for at least one of the D unused cells.
-/

namespace DSA.Hardness
open Finset

namespace Prefix.Framed
variable {I : Type} [Fintype I] {S : Prefix I} {m D w k : ℕ}
    {s : Spacing.Line ((2*m-1)*w+D) w} {A : Finset ℕ} {y : I → ℕ}
    (fit : S.Framed m D w s A y)

include fit

theorem missing_rooms (t : ℕ) (full : (∑ i ∈ S.input.live t, S.height i) = m*w) :
    (univ.filter (fun p : ↥A =>
      (∑ i ∈ within (S.input.live t) y w p, S.height i) ≠ w)).card ≤ D := by
  let load (p : ↥A) := ∑ i ∈ within (S.input.live t) y w p, S.height i
  have space (p : ↥A) : load p + (if load p ≠ w then 1 else 0) ≤ w := by
    have le : load p ≤ w := fit.inner t p
    split <;> omega
  have h := sum_le_sum (s := univ) (fun p _ => space p)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_coe, smul_eq_mul] at h
  have cover := (fit.gaps.partition_sum _ y S.height).trans full
  have out := fit.outer t
  have size := congrArg (· * w) fit.size
  rw [Nat.add_mul] at size
  rw [card_eq_sum_ones, sum_filter]
  unfold load at h
  omega

/-- Select a common set of rooms that are full throughout the specified
checkpoints and satisfy capacity at every slot. -/
theorem selected (time : ℕ → ℕ)
    (full : ∀ j, j < k → (∑ i ∈ S.input.live (time j), S.height i) = m*w) :
    ∃ B : Finset ↥A, A.card ≤ B.card + k*D ∧
      ∃ f : ↥B → Finset I, (∀ r p, r ≠ p → Disjoint (f r) (f p)) ∧
      (∀ r t, (∑ i ∈ S.present (f r) t, S.height i) ≤ w) ∧
      ∀ r j, j < k → (∑ i ∈ S.present (f r) (time j), S.height i) = w := by
  let bad (j : ℕ) := univ.filter (fun p : ↥A =>
    (∑ i ∈ within (S.input.live (time j)) y w p, S.height i) ≠ w)
  let failed := (range k).biUnion bad
  let B := univ \ failed
  have bound : failed.card ≤ k*D := by
    refine card_biUnion_le.trans ((sum_le_sum (fun j hj =>
      fit.missing_rooms (time j) (full j (mem_range.mp hj)))).trans_eq ?_)
    rw [sum_const,card_range,smul_eq_mul]
  have at_slot (t : ℕ) (p : ↥A) :
      S.present (within univ y w p) t = within (S.input.live t) y w p := by
    ext i
    simp [within]
  refine ⟨B, ?_, fun r => within univ y w r.val, ?_, ?_, ?_⟩
  · unfold B
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_coe]
    omega
  · intro r p hn
    refine disjoint_left.mpr ?_
    intro i hi hj
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    rcases fit.gaps.apart _ r.val.property _ p.val.property
      (fun e => hn (Subtype.ext (Subtype.ext e))) with h | h <;> omega
  · intro p t
    rw [at_slot]
    exact fit.inner t p.val
  · intro r j hj
    rw [at_slot]
    by_contra ne
    exact (mem_sdiff.mp r.property).2 (mem_biUnion.mpr
      ⟨j,mem_range.mpr hj,mem_filter.mpr ⟨mem_univ _,ne⟩⟩)

end Prefix.Framed

namespace Two

variable {m q h L D : ℕ} {v W : Fin 3 → Fin m → Fin q}
    {s : Spacing.Line ((2*m-1)*(4*h+2)+D) (4*h+2)} {A : Finset ℕ}
local notation "T" => compile (steps (program v W L)) q h

theorem even_rooms (hw : Lists v W) (hm : 0 < m) (hh : 3 ≤ h)
    {y : (T hm hh).Job → ℕ} (fit : (T hm hh).tape.Framed m D (4*h+2) s A y) :
    let C := T hm hh
    ∃ B : Finset ↥A, A.card ≤ B.card + (42*L+11)*D ∧
      ∃ f : ↥B → Finset C.Job, (∀ r p, r ≠ p → Disjoint (f r) (f p)) ∧
      (∀ r t, (∑ i ∈ C.tape.present (f r) t, C.tape.height i) ≤ 4*h+2) ∧
      ∀ r n, n ≤ C.last → n % 2 = 0 →
        (∑ i ∈ C.tape.present (f r) (C.checkpoint n), C.tape.height i) = 4*h+2 := by
  intro C
  have last : C.last + 1 = 84*L+21 := program_checkpoints v W L h hm hh
  have full (j : ℕ) (hj : j < 42*L+11) :
      (∑ i ∈ C.tape.input.live (C.checkpoint (2*j)), C.tape.height i) = m*(4*h+2) :=
    program_full hw L hm hh (2*j) (by change 2*j ≤ C.last; omega) (by omega)
  obtain ⟨B,hB,f,sep,cap,all⟩ := fit.selected (fun j => C.checkpoint (2*j)) full
  refine ⟨B,hB,f,sep,cap,?_⟩
  intro r n hn he
  obtain ⟨j,rfl⟩ : ∃ j, n = 2*j := ⟨n/2, by omega⟩
  exact all r j (by omega)

/-- Each of the 42L+11 even checkpoints can cost at most D selected rooms. -/
theorem framed_matching (hq : q ≤ m) (hL : m ≤ 2^L) (hw : Lists v W)
    (hm : 0 < m) (hh : 3 ≤ h)
    {y : (T hm hh).Job → ℕ} (fit : (T hm hh).tape.Framed m D (4*h+2) s A y) :
    ∃ M : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑M) ∧
      q ≤ M.card + (m-A.card) + (42*L+11)*D := by
  obtain ⟨B,hB,f,sep,cap,all⟩ := even_rooms hw hm hh fit
  obtain ⟨_,M,inj,size⟩ := program_reads hq hL hw hm hh f sep cap all
  rw [Fintype.card_coe] at size
  exact ⟨M,inj,by omega⟩

end Two
end DSA.Hardness
