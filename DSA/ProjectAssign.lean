/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectShares

@[expose] public section

namespace DSA.Project
open Finset
open scoped Classical
noncomputable section

/-! Move the tiny fractions to boxes, and recover the physical
entry belonging to each selected room number. Private jobs need no
rounding. Each of them receives either a whole entry or overflow. -/

open Box.Availability
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι} {p : Params}
  {y : ι → ℝ} {H : ℝ} {P : Partition X p y} {Q : Frame X p y H}
  {k : ℕ} {e : Entry ι} {i : ι} {t : ℚ}
variable {γ : Type} [Fintype γ] [DecidableEq γ] {Y : Instance γ} {M : Menu P Q}

def Params.error (p : Params) : ℚ :=
  10*(Fintype.card (Label p):ℚ)*p.τ + (1+Fintype.card (Label p):ℚ)*p.B

abbrev Place (ι : Type) := Option (Entry ι)

namespace Menu
variable (M : Menu P Q)

def Individual (i : ι) (d : Place ι) :=
  match d with
  | none => X.height i ≤ p.η ∧ ∀ t, X.Active i t → served (M.entries (P.part t)) i = 0
  | some e => e.gain i = X.height i ∧ ∀ t, X.Active i t → e ∈ M.entries (P.part t)

theorem assign (i : ι) (hi : p.h < X.height i) : ∃ d, M.Individual i d := by
  by_cases hl : p.η < X.height i
  · refine ⟨some (solo Q.toLayout (Frame.f p) i),?_,fun t _ => M.pin _ _ (mem_large.mpr hl)⟩
    simp [solo,bill]
  have hs := le_of_not_gt hl
  by_cases hh : ∃ e ∈ M.entries (P.index i), 0 < e.gain i
  · obtain ⟨e,he,hg⟩ := hh
    refine ⟨some e,((M.plan _).good e he).whole i hi hg,?_⟩
    intro t ht
    rw [M.stays hs he hg ht]
    exact he
  refine ⟨none,hs,?_⟩
  intro t ht
  refine sum_eq_zero fun e he => le_antisymm (le_of_not_gt ?_) (((M.plan _).good e he).nonneg i)
  intro hg
  have hk := (M.restrict hs he hg).2
  exact hh ⟨e,hk.symm ▸ he,hg⟩

def Receiver (Y : Instance γ) (b : γ) (l : Label p) (d : Place ι) :=
  match d with
  | none => l = none
  | some e => ∀ t, Y.Active b t → e ∈ rooms (M.entries (P.part t)) ∧
      M.label (P.part t) e = l ∧ e.Busy X t

omit [Fintype γ] [DecidableEq γ] in
theorem receiver (Y : Instance γ) (b : γ) (l : Label p)
    (h : eligible Y M.allowed b l) : ∃ d, M.Receiver Y b l d := by
  by_cases hl : l = none
  · exact ⟨none,hl⟩
  obtain ⟨e,he,he',_⟩ := (h _ (Y.active_start b)).resolve_left hl
  refine ⟨some e,?_⟩
  intro t ht
  have hk := M.one_part hl h ht
  obtain ⟨f,hf,hf',hb⟩ := (h t ht).resolve_left hl
  rw [hk] at he he'
  have heq := M.label_inj he hf (he'.trans hf'.symm)
  exact ⟨he,he',heq.symm ▸ hb⟩

end Menu

structure Route (M : Menu P Q) (Y : Instance γ) where
  a : ι → Place ι
  b : γ → Place ι
  l : γ → Label p
  individual : ∀ i, p.h < X.height i → M.Individual i (a i)
  receiver : ∀ j, M.Receiver Y j (l j) (b j)
  height : ∀ j, Y.height j = p.B
  bound : ∀ d t, load Y (fun j => if l j = d then Y.height j else 0) t ≤
      (∑ i ∈ Box.here X (tiny X p) t, M.share i d) + p.error

namespace Route

theorem construct (M : Menu P Q) (hc : Box.Compressed X p.τ (tiny X p) Y) :
    Nonempty (Route M Y) := by
  obtain ⟨w,hw,hl⟩ := hc.transfer M.allocation (o := none) (fun _ => Or.inl rfl)
  obtain ⟨l,hg,hb⟩ := hw.round_boxes p.Bp hc.height
  choose b h using fun j => M.receiver Y j (l j) (hg j)
  choose! a ha using M.assign
  refine ⟨⟨a,b,l,ha,h,hc.height,?_⟩⟩
  intro d t
  have hh := (abs_le.mp (hb d t)).2
  have he : ∀ j, Y.height j = p.B := hc.height
  simp only [he]
  unfold Params.error
  linarith [hl d t]

variable (r : Route M Y)

omit [DecidableEq γ] in
theorem chosen {e : Entry ι} (hi : p.h < X.height i) (h : r.a i = some e) :
    e.gain i = X.height i ∧ ∀ t, X.Active i t → e ∈ M.entries (P.part t) := by
  have hh := r.individual i hi
  rw [h] at hh
  exact hh

omit [DecidableEq γ] in
theorem missed (hi : p.h < X.height i) (h : r.a i = none) :
    X.height i ≤ p.η ∧ ∀ t, X.Active i t → served (M.entries (P.part t)) i = 0 := by
  have hh := r.individual i hi
  rw [h] at hh
  exact hh

omit [DecidableEq γ] in
theorem packed {e : Entry ι} {j : γ} (h : r.b j = some e) :
    ∀ t, Y.Active j t → e ∈ rooms (M.entries (P.part t)) ∧
      M.label (P.part t) e = r.l j ∧ e.Busy X t := by
  have hh := r.receiver j
  rw [h] at hh
  exact hh

omit [DecidableEq γ] in
theorem spilled {j : γ} (h : r.b j = none) : r.l j = none := by
  have hh := r.receiver j
  rw [h] at hh
  exact hh

end Route

end
end DSA.Project
