/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.TransferPlacement
public import DSA.ReserveTransferSupport

@[expose] public section

/-!
# Load accounting before transfer rounding

At any slot the complement of the transfer set consists of requests
discarded at boundaries and requests still at home. In the latter family
only failed cell assignments and intermediate bands use overflow.
-/

namespace DSA.Parameters.Trial
open Address Time Finset Reserve.Scales

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {I : Finset (Ranked ι)} {t : ℚ} {y : ι → ℚ} {q : Ranked ι}
    {a : T.State y} {g : Ranked ι → Choice D} {Q : Finset (Ranked ι)}
    {keep : Ranked ι → Bool}

def Passed (h : T.Witness y) (keep : Ranked ι → Bool) : Prop :=
  ∀ q, keep q ↔ ¬T.straddles y q.label ∧ ¬crosses h q

def AtSlot (T : Trial X D H) (y : ι → ℚ) (a : T.State y) (keep : Ranked ι → Bool)
    (q : Ranked ι) (u : Choice D) : Prop :=
  (keep q → T.AtHome y a q.label u) ∧ (¬ keep q → u = .inl none)

theorem AtSlot.eligible {u : Choice D} (hp : T.AtSlot y a keep q u) (hq : q ∈ T.ranks) :
    legal (T.rounded.height q.label) u := by
  by_cases hk : keep q
  · exact (hp.1 hk).eligible (T.root_job hq)
  rw [hp.2 hk]
  exact (T.flexible _).mp (T.root_job hq)

theorem AtSlot.at_home {u : Choice D} (hp : T.AtSlot y a keep q u) (hu : u ≠ .inl none) :
    keep q ∧ T.AtHome y a q.label u := by
  have hh := of_not_not fun hn => hu (hp.2 hn)
  exact ⟨hh,hp.1 hh⟩

theorem Witness.boundary_loss (h : T.Witness y) (hk : Passed h keep)
    (hq : Q ⊆ T.rankedAt T.root t) (hn : ∀ q ∈ Q, ¬keep q) :
    ∑ q ∈ Q, T.rounded.height q.label ≤ 2 * error D := by
  classical
  let p (q : Ranked ι) := T.straddles y q.label
  rw [← sum_filter_add_sum_filter_not Q p,two_mul]
  refine add_le_add (h.straddling_loss _ ((filter_subset _ _).trans hq)
    (fun q hq => (mem_filter.mp hq).2)) (h.period_loss _ ((filter_subset _ _).trans hq)
    (fun q hq => (mem_filter.mp hq).2) ?_)
  intro q hq'
  by_contra hc
  exact hn q (mem_filter.mp hq').1 ((hk q).mpr ⟨(mem_filter.mp hq').2,hc⟩)

def bandLimit (D : ℕ) := 32 / (D : ℚ) + error D + stages D * error D ^ 2

def BandsBounded (T : Trial X D H) (y : ι → ℚ) (a : T.State y)
    (home : Finset (Ranked ι)) : Prop :=
  ∀ P ⊆ home, (∀ q ∈ P, T.BandAt y a q.label) →
    ∑ q ∈ P, T.rounded.height q.label ≤ bandLimit D

theorem Witness.home_overflow (h : T.Witness y) (hk : Passed h keep)
    (hq : Q ⊆ T.rankedAt T.root t) (hg : ∀ q ∈ Q, T.AtSlot y a keep q (g q))
    (hb : T.BandsBounded y a (Q.filter fun q => keep q)) :
    T.placedMass Q g none ≤ 2 * error D + (2 * β (base D) + bandLimit D) := by
  classical
  let O := Q.filter fun q => g q = .inl none
  let F := O.filter fun q => keep q
  have ho : O ⊆ T.rankedAt T.root t := (filter_subset _ _).trans hq
  have hf : F ⊆ T.rankedAt T.root t := (filter_subset _ _).trans ho
  rw [placedMass,← sum_filter,← sum_filter_add_sum_filter_not O (fun q => ¬keep q)]
  refine add_le_add (h.boundary_loss hk ((filter_subset _ _).trans ho)
    (fun _ hm => (mem_filter.mp hm).2)) ?_
  simp only [not_not]
  rw [← sum_filter_add_sum_filter_not F (fun q => T.failed y a q.label)]
  refine add_le_add (h.miss_loss _ ((filter_subset _ _).trans hf)
    (fun _ hm => (mem_filter.mp hm).2)) (hb _ ?_ ?_)
  · intro q hq
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (mem_filter.mp hq).1
    exact mem_filter.mpr ⟨(mem_filter.mp h₁).1,h₂⟩
  · intro q hq
    obtain ⟨hm,hn⟩ := mem_filter.mp hq
    obtain ⟨ho,hk⟩ := mem_filter.mp hm
    obtain ⟨hh,he⟩ := mem_filter.mp ho
    have hh' := (hg q hh).1 hk
    rw [he] at hh'
    exact Or.resolve_left hh' hn

theorem overflow_limit (hd : 1024 ≤ D) :
    2 * error D + (2 * β (base D) + bandLimit D) +
      (2 / ((D : ℚ) + 1) + 3 * stages D * error D) ≤ 36 / D := by
  have hd' : (1024 : ℚ) ≤ D := by exact_mod_cast hd
  have hp : (0 : ℚ) < D := by linarith
  have hs : (1 : ℚ) ≤ base D := by exact_mod_cast base_pos hd
  have hb : β (base D) ≤ 1 / base D :=
    one_div_le_one_div_of_le (by linarith) (le_self_pow₀ hs (by decide : 15 ≠ 0))
  have hr : 9 * (stages D : ℚ) * D ≤ base D := by exact_mod_cast room hd
  have h := Reserve.loss_budget (by exact_mod_cast stages_pos hd : (1 : ℚ) ≤ stages D)
    (by linarith : 1 ≤ (D : ℚ)) hr hb
  have he : 5 / (D : ℚ) ≤ 6 / ((D : ℚ)+1) := by
    rw [div_le_div_iff₀ hp (by positivity)]
    linarith
  have heq : 9 / (D : ℚ) - 5 / D + 32 / D = 36 / D := by ring
  unfold bandLimit error
  linarith

theorem home_cell (hg : ∀ q ∈ Q, T.AtSlot y a keep q (g q)) (c : Cell D) :
    T.placedMass Q g (some c) ≤ T.homeMass y (Q.filter fun q => keep q) c := by
  classical
  rw [placedMass,← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (T.rounded.pos _).le)
  intro q hq
  obtain ⟨hm,he⟩ := mem_filter.mp hq
  have h := hg q hm
  rw [he] at h
  obtain ⟨hk,hh⟩ := h.at_home (by simp)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hm,hk⟩,hh.2.2⟩

end DSA.Parameters.Trial
