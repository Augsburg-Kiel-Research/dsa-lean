/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectMenu

@[expose] public section

namespace DSA.Project
open Finset
open scoped Classical
noncomputable section

/-! Reusing room names across cut boundaries.

We record the parity of the rank of the time part among the parts
with request starts. A box has an interval lifetime. If it always
uses one label, it cannot meet two different parts: an intervening
part of opposite parity would have to contain one of its slots.
This implements the separating-slot convention without changing
the time coordinates of the compression. -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι} {p : Params}
  {y : ι → ℝ} {H : ℝ} {P : Partition X p y} {Q : Frame X p y H}
  {k : ℕ} {e : Entry ι} {i : ι} {t : ℚ}

namespace Partition
variable (P : Partition X p y)

def support := univ.image P.index

def phase (k : ℕ) : Fin 2 :=
  ⟨(P.support.filter (· < k)).card % 2, Nat.mod_lt _ (by decide)⟩

theorem phase_change {k l : ℕ} (hk : k ∈ P.support) (hl : l ∈ P.support)
    (h : k < l) : ∃ j ∈ P.support, k < j ∧ j ≤ l ∧ P.phase k ≠ P.phase j := by
  let S := P.support.filter (k < ·)
  have hl' : l ∈ S := mem_filter.mpr ⟨hl,h⟩
  let j := S.min' ⟨l,hl'⟩
  have hj : j ∈ S := min'_mem _ _
  obtain ⟨hj,hk'⟩ := mem_filter.mp hj
  refine ⟨j,hj,hk',min'_le _ _ hl',?_⟩
  have he : P.support.filter (· < j) = insert k (P.support.filter (· < k)) := by
    ext x
    simp only [mem_filter,mem_insert]
    constructor
    · rintro ⟨hx,hx'⟩
      rcases lt_trichotomy x k with h1|h1|h1
      · exact .inr ⟨hx,h1⟩
      · exact .inl h1
      exact (hx'.not_ge (show j ≤ x from min'_le S x (mem_filter.mpr ⟨hx,h1⟩))).elim
    rintro (rfl|⟨hx,hx'⟩)
    · exact ⟨hk,hk'⟩
    exact ⟨hx,hx'.trans hk'⟩
  intro hn
  have hh := congrArg Fin.val hn
  simp only [phase,he,card_insert_of_notMem (show k ∉ P.support.filter (· < k) by simp)] at hh
  omega

theorem phase_const {s t : ℚ} (hst : s ≤ t)
    (hs : P.part s ∈ P.support) (ht : P.part t ∈ P.support)
    (h : ∀ u, s ≤ u → u ≤ t → P.phase (P.part s) = P.phase (P.part u)) :
    P.part s = P.part t := by
  apply (P.mono hst).eq_or_lt.resolve_right
  intro hn
  obtain ⟨j,hj,h1,h2,h3⟩ := P.phase_change hs ht hn
  rcases h2.eq_or_lt with rfl|h2
  · exact h3 (h t hst le_rfl)
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  have hu : s ≤ X.start i :=
    le_of_not_gt fun he => h1.not_ge (P.mono he.le)
  have hv : X.start i ≤ t :=
    le_of_not_gt fun he => h2.not_ge (P.mono he.le)
  exact h3 (h _ hu hv)

end Partition

abbrev Label (p : Params) := Option (Fin 2 × Fin p.N)

namespace Menu
variable (M : Menu P Q)

def number (k : ℕ) (e : ↥(rooms (M.entries k))) : Fin p.N :=
  ⟨(Fintype.equivFin _ e).val,lt_of_lt_of_le (Fintype.equivFin _ e).isLt
    (by simpa using (M.plan k).count)⟩

def label (k : ℕ) (e : Entry ι) : Label p :=
  if h : e ∈ rooms (M.entries k) then some (P.phase k,M.number k ⟨e,h⟩) else none

theorem label_ne (he : e ∈ rooms (M.entries k)) : M.label k e ≠ none := by
  simp [label,he]

theorem label_inj {f : Entry ι} (he : e ∈ rooms (M.entries k))
    (hf : f ∈ rooms (M.entries k)) (h : M.label k e = M.label k f) : e = f := by
  simp only [label,he,hf,↓reduceDIte,Option.some.injEq,Prod.mk.injEq,true_and] at h
  have hh := (Fintype.equivFin ↥(rooms (M.entries k))).injective
    (show Fintype.equivFin _ (⟨e,he⟩ : ↥(rooms (M.entries k))) =
      Fintype.equivFin _ (⟨f,hf⟩ : ↥(rooms (M.entries k))) from Fin.ext (congrArg (Fin.val (n := p.N)) h))
  exact congrArg Subtype.val hh

def allowed (d : Label p) (t : ℚ) : Prop :=
  d = none ∨ ∃ e ∈ rooms (M.entries (P.part t)),
    M.label (P.part t) e = d ∧ e.Busy X t

theorem phase_at {d : Fin 2 × Fin p.N} (h : M.allowed (some d) t) :
    P.part t ∈ P.support ∧ P.phase (P.part t) = d.1 := by
  obtain ⟨e,he,hg,i,hi,hpos⟩ := h.resolve_left (by simp)
  have hh := M.restrict (M.shared_small he hpos) (mem_filter.mp he).1 hpos
  refine ⟨mem_image.mpr ⟨i,mem_univ _,hh.2⟩,?_⟩
  rw [label,dite_eq_left he] at hg
  exact congrArg Prod.fst (Option.some.inj hg)

theorem one_part {γ : Type} {Y : Instance γ} {b : γ} {d : Label p}
    (hd : d ≠ none) (h : ∀ t, Y.Active b t → M.allowed d t) (ht : Y.Active b t) :
    P.part (Y.start b) = P.part t := by
  obtain _|d := d
  · exact (hd rfl).elim
  have hs := M.phase_at (h _ (Y.active_start b))
  exact P.phase_const ht.1 hs.1 (M.phase_at (h _ ht)).1 fun u hu hv =>
    hs.2.trans (M.phase_at (h u ⟨hu,hv.trans_lt ht.2⟩)).2.symm

end Menu

end
end DSA.Project
