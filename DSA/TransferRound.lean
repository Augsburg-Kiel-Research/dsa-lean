/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.TransferGroup

@[expose] public section

/-!
# All transfer groups at once

Group the requests by their distribution. This may merge groups from
unrelated nodes and never increases the number active at any one slot.
-/

namespace DSA.Parameters.Trial
open Address Time Finset

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {I : Finset (Ranked ι)}
    {w : Ranked ι → Shared D → ℚ}

theorem round_all (hI : I ⊆ T.ranks) (hw : ∀ q ∈ I, T.ValidWeights q (w q))
    (hk : ∀ t ∈ T.root.times, ((T.activePart I t).image w).card ≤ stages D * D) :
    ∃ f : Ranked ι → Shared D, (∀ q ∈ I, 0 < w q (f q)) ∧ ∀ c t, t ∈ T.root.times →
      (∑ q ∈ T.activePart I t, if f q = c then T.rounded.height q.label else 0) ≤
        (1+error D/16) * (∑ q ∈ T.activePart I t, T.rounded.height q.label * w q c) +
          error D * scaleOf c / 1000 := by
  classical
  let G (v : Shared D → ℚ) := I.filter fun q => w q = v
  have hv (v : Shared D → ℚ) : ∀ q ∈ G v, T.ValidWeights q v := by
    intro q hq
    obtain ⟨h,e⟩ := mem_filter.mp hq
    exact e ▸ hw q h
  choose g hpos hr using fun v => round_group ((filter_subset _ I).trans hI) (hv v)
  let f (q : Ranked ι) := g (w q) q
  refine ⟨f,fun q hq => hpos _ q (mem_filter.mpr ⟨hq,rfl⟩),fun c t ht => ?_⟩
  let V := (T.activePart I t).image w
  have hsum (b : Ranked ι → ℚ) :
      ∑ v ∈ V, ∑ q ∈ T.activePart (G v) t, b q = ∑ q ∈ T.activePart I t, b q := by
    have hg (v : Shared D → ℚ) :
        T.activePart (G v) t = (T.activePart I t).filter fun q => w q = v := by
      ext q
      simp only [activePart_mem,G,mem_filter,and_assoc,and_left_comm,and_comm]
    simp_rw [hg]
    exact sum_fiberwise_of_maps_to (g := w) (fun q hq => mem_image_of_mem w hq) _
  have one (v : Shared D → ℚ) :
      (∑ q ∈ T.activePart (G v) t, if f q = c then T.rounded.height q.label else 0) ≤
        (1+error D/16) * (∑ q ∈ T.activePart (G v) t, T.rounded.height q.label * w q c) +
          slack c := by
    have eq (q : Ranked ι) (h : q ∈ T.activePart (G v) t) : w q = v :=
      (mem_filter.mp (activePart_mem.mp h).1).2
    refine le_trans (le_of_eq (sum_congr rfl ?_)) ((hr v c t ht).trans ?_)
    · intro q hq
      simp only [f,eq q hq]
    apply le_of_eq
    congr 2
    exact sum_congr rfl fun q hq => by rw [eq q hq]
  have h := sum_le_sum (s := V) fun v _ => one v
  rw [hsum,sum_add_distrib,← mul_sum,hsum,sum_const,nsmul_eq_mul] at h
  exact h.trans (add_le_add_right ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hk t ht)) (slack_nonneg T.large c)).trans (slack_total T.large c)) _)

def fractionalLimit : Shared D → ℚ
  | none => 36 / D
  | some c => cellWidth c

theorem absorb_slack (hd : 1024 ≤ D) (c : Shared D) :
    (1+error D/16) * fractionalLimit c + error D * scaleOf c / 1000 ≤ rankedLimit c := by
  have ha := error_pos hd
  cases c with
  | some c =>
    rw [fractionalLimit,scaleOf,rankedLimit]
    nlinarith [mul_pos ha (cell_pos hd c)]
  | none =>
    have hd' : (1024 : ℚ) ≤ D := by exact_mod_cast hd
    have hp : (0 : ℚ) < D := by linarith
    have h := error_le hd
    have hs : error D * D ≤ 1 := (le_div_iff₀ hp).mp h
    have he : error D ≤ 1/1024 := h.trans (one_div_le_one_div_of_le (by norm_num) hd')
    rw [fractionalLimit,scaleOf,rankedLimit]
    field_simp
    linarith

end DSA.Parameters.Trial
