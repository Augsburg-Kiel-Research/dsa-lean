/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepSeatAdmissible
public import DSA.BoxExpand
public import DSA.BoxPack

@[expose] public section

/-!
# A sweep trial from the normalized instance

The compression, expansion and packing functions are chosen before a
ranked comparison is supplied. The comparison only proves existence of
an accepting path. The dynamic program finds its own path.
-/
namespace DSA.Parameters.Trial
open Finset DSA.Time DSA.Address

variable {ι γ κ : Type} [Fintype ι] {X : Instance ι} {ε H : ℚ}

theorem relabel_live [Fintype γ] [Fintype κ] (Z : Instance γ) (e : κ ≃ γ) (t : ℚ) :
    ((relabel Z e).live t).card = (Z.live t).card := by
  refine card_bij (fun i _ => e i) ?_ (fun _ _ _ _ he => e.injective he) ?_
  · intro i hi
    exact Z.mem_live.mpr ((relabel Z e).mem_live.mp hi)
  · intro j hj
    refine ⟨e.symm j,(relabel Z e).mem_live.mpr ?_,e.apply_symm_apply _⟩
    change Z.Active (e (e.symm j)) t
    rw [Equiv.apply_symm_apply]
    exact Z.mem_live.mp hj

variable (T : Trial X (Sweep.D ε) H)

/-- The normalized instance has been converted to the finite sweep input.
The upper bounds are on numbers of objects, choices and active labels. -/
structure Prepared (P : Sweep.Trial ι) : Prop where
  ready : P.Ready X ε (error (Sweep.D ε)) (tau (Sweep.D ε))
    (Box.rho (error (Sweep.D ε))) H
  count : P.n ≤ Fintype.card ι
  choices : P.cap = cap (Sweep.D ε)
  cells : P.m = destinations (Sweep.D ε) (base (Sweep.D ε))
  live : ∀ t, (P.objects.live t).card ≤ 2*tinyDen (Sweep.D ε) (base (Sweep.D ε))
  accepts : ∀ g a, T.GridPlacement g a → ∃ z, P.layout.Admissible P.objects P.cap z

theorem prepare : ∃ P, T.Prepared P := by
  classical
  obtain ⟨γ,hγ,Y,hc⟩ := T.compress_tiny
  let e := (Fintype.equivFin (T.Object γ)).symm
  let Z := relabel (T.objects Y) e
  obtain ⟨owner,offset,hex⟩ := T.objects_expansion hc
  have ha : error (Sweep.D ε) ≤ 1 :=
    (error_le T.large).trans ((div_le_one (by exact_mod_cast stages_base_pos T.large)).mpr
      (by exact_mod_cast stages_base_pos T.large))
  let pack := Box.Algorithm.smallPack Z (error (Sweep.D ε))
  have hp := Box.Algorithm.smallPack_spec Z (error_pos T.large) ha
  refine ⟨trial Z (e.symm ∘ owner) offset pack T.large,?_,T.objects_count hc,
    rfl,shared_count _,?_,?_⟩
  · exact Address.ready (ε := ε) (H := H) T.large X Z (expansion_relabel hex e) hp
  · intro t
    exact (relabel_live _ e t).le.trans (T.objects_live hc t)
  · intro g a h
    exact h.relabel_admissible hc e
where
  stages_base_pos {D : ℕ} (h : 1024 ≤ D) : 0 < D := by omega

theorem Prepared.tests {T : Trial X (Sweep.D ε) H} {P : Sweep.Trial ι} (h : T.Prepared P) :
    P.objects.trials (Sweep.checkStarts P.objects (P.layout.rules P.objects) P.cap) P.cap
      (P.objects.arrivals (List.finRange P.n)).reverse [] ≤
      Fintype.card ι * (cap (Sweep.D ε) + 1)^(2*tinyDen (Sweep.D ε) (base (Sweep.D ε))) := by
  apply (P.tests_le h.live).trans
  rw [h.choices]
  exact Nat.mul_le_mul_right _ h.count

theorem degree_large (hε : 0 < ε) : 1024 ≤ Sweep.D ε :=
  Nat.le_mul_of_pos_right _ (Nat.ceil_pos.mpr (one_div_pos.mpr hε))

variable (X)

/-- Ranked comparison existence is the remaining hypothesis on the
part of the argument preceding restoration. -/
def RankedComparison (ε : ℚ) : Prop :=
  ∀ (H : ℚ) (T : Trial X (Sweep.D ε) H), X.Feasible H → ∃ g a, T.GridPlacement g a

theorem prepare_all [Nonempty ι] (hε : 0 < ε) :
    ∃ make : ℚ → Sweep.Trial ι, ∀ H (T : Trial X (Sweep.D ε) H), T.Prepared (make H) := by
  classical
  have hex (H : ℚ) : ∃ P, ∀ T : Trial X (Sweep.D ε) H, T.Prepared P := by
    by_cases h : Trial X (Sweep.D ε) H
    · obtain ⟨P,hP⟩ := h.prepare
      exact ⟨P,fun _ => hP⟩
    · have h₀ : Trial X (Sweep.D ε) X.peak := ⟨degree_large hε,X.peak_pos,le_rfl⟩
      obtain ⟨P,_⟩ := h₀.prepare
      exact ⟨P,fun ht => (h ht).elim⟩
  exact ⟨fun H => (hex H).choose,fun H => (hex H).choose_spec⟩

theorem search_from_ranked [Nonempty ι] (hε : 0 < ε)
    (make : ℚ → Sweep.Trial ι)
    (hm : ∀ H (T : Trial X (Sweep.D ε) H), T.Prepared (make H))
    (hr : RankedComparison X ε) :
    ∃ C y, Sweep.search X ε (error (Sweep.D ε)) (tau (Sweep.D ε)) make = some (C, y) ∧
      X.Approx (1+ε) (fun i => (y i : ℝ)) C := by
  have hd := degree_large hε
  have trial (H : ℚ) (hH : X.peak ≤ H) : Trial X (Sweep.D ε) H :=
    ⟨hd,X.peak_pos.trans_le hH,hH⟩
  refine Sweep.search_approx_of_comparison X hε (error_pos hd).le (error_le hd)
    (tau_pos hd).le (tau_le hd) make (fun H hH => (hm H (trial H hH)).ready) ?_
  intro H hH
  obtain ⟨y,hy⟩ := id hH
  have ht := trial H (by exact_mod_cast hy.peak_le)
  obtain ⟨g,a,hg⟩ := hr H ht hH
  exact (hm H ht).accepts g a hg

end DSA.Parameters.Trial
