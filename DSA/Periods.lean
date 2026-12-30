/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Rows
public import DSA.TimeCopy

@[expose] public section

/-!
# Period boundaries at all scales

For a fixed slot and depth, the unit coordinate is common to all active
requests that reach this depth. Before a request's last depth the whole
lifetime is in one unit. At the last depth the coordinate difference is
at most two.
-/
namespace DSA.Time
open Finset
variable {ι : Type} {X : Instance ι} {α a : ℚ} {R U V : Node ι}
    {d p : ℕ} {q : Ranked ι} {s t : ℚ}

theorem branch_coord (hc : V ∈ children X α a U) (hs : s ∈ V.times) (ht : t ∈ V.times) :
    coord (marks X α U) s = coord (marks X α U) t := by
  obtain ⟨r,k,rfl⟩ := (mem_children.mp hc).2
  exact ((mem_slots X |>.mp hs).2.1.coord_eq).symm.trans (mem_slots X |>.mp ht).2.1.coord_eq

theorem coord_diff {M : Finset ℚ} {i : ι} (h : ¬ Long X M i)
    (hs : X.Active i s) (ht : X.Active i t) :
    coord M s ≤ coord M t + 2 := by
  rcases le_total s t with hl | hl
  · have := coord_mono M hl
    omega
  have sub : M.filter (fun u => u ≤ s) ⊆ M.filter (fun u => u ≤ t) ∪ hits X M i := by
    intro u hu
    obtain ⟨hm,h₁⟩ := mem_filter.mp hu
    rcases le_total u t with h₂ | h₂
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,h₂⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,active_between X ht hs h₂ h₁⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  unfold coord
  unfold Long at h
  omega

theorem Ranked.Valid.distance (h : Ranked.Valid X α a R p q)
    (hs : q.Active X s) (ht : q.Active X t) :
    coord (marks X α q.node) s ≤ coord (marks X α q.node) t + 2 := by
  obtain ⟨i,d,U,_|V⟩ := q
  · exact coord_diff (i := i) h.2.2 hs.2 ht.2
  · exact le_trans (branch_coord h.2.2.2.2.1 hs ht).le (by omega)

noncomputable def axis (X : Instance ι) (α a : ℚ) (R : Node ι) (d : ℕ) (t : ℚ) : ℤ := by
  classical
  exact if h : ∃ U ∈ level X α a R d, t ∈ U.times then
    coord (marks X α h.choose) t else 0

theorem axis_eq (hu : U ∈ level X α a R d) (ht : t ∈ U.times) :
    axis X α a R d t = coord (marks X α U) t := by
  have h : ∃ U ∈ level X α a R d, t ∈ U.times := ⟨U,hu,ht⟩
  rw [axis,dite_eq_left h,level_unique h.choose_spec.1 hu h.choose_spec.2 ht]

theorem Ranked.Valid.axis_bound (h : Ranked.Valid X α a R p q) (hd : d ≤ q.depth)
    (hs : q.Active X s) (ht : q.Active X t) :
    axis X α a R d s ≤ axis X α a R d t + 2 := by
  have hs' := (h.original hs).1
  have ht' := (h.original ht).1
  rcases hd.eq_or_lt with rfl | hl
  · rw [axis_eq h.2.1.node hs',axis_eq h.2.1.node ht']
    exact h.distance hs ht
  obtain ⟨V,hv,hsub,_⟩ := ancestor h.2.1.node (show d+1 ≤ q.depth from hl)
  obtain ⟨U,hu,hc⟩ := level_next.mp hv
  have hs'' := hsub hs'
  have ht'' := hsub ht'
  rw [axis_eq hu ((child_step hc).times hs''),axis_eq hu ((child_step hc).times ht''),
    branch_coord hc hs'' ht'']
  omega

end DSA.Time

namespace DSA.Parameters.Trial
open Time Finset Reserve.Boundary Address

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {y : ι → ℚ} {q : Ranked ι} {t : ℚ}

abbrev Home (D : ℕ) := Rows ((base D)^8) ((base D)^392)

set_option exponentiation.threshold 512
theorem home_card (D : ℕ) : Fintype.card (Home D) = rows (base D) := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← pow_add]
  rfl

noncomputable def serial (D : ℕ) : Home D ≃ Fin (rows (base D)) :=
  Fintype.equivFinOfCardEq (home_card D)

noncomputable def Witness.home (h : T.Witness y) (i : ι) : Home D :=
  (serial D).symm ⟨rowNum D (y i),(h.row i).1⟩

theorem Witness.home_index (h : T.Witness y) (i : ι) :
    (serial D (h.home i)).val = rowNum D (y i) := by simp [home]

noncomputable def position (T : Trial X D H) :=
  axis T.envelopes (markSize D) (error D) T.root

def crosses (h : T.Witness y) (q : Ranked ι) :=
  ∃ d ≤ q.depth, ∃ s u b, q.Active T.envelopes s ∧ q.Active T.envelopes u ∧
    T.position d s < Reserve.Boundary.cut (h.home q.label) b ∧
      Reserve.Boundary.cut (h.home q.label) b ≤ T.position d u

theorem Witness.period_loss (h : T.Witness y) (Q : Finset (Ranked ι))
    (hq : Q ⊆ T.rankedAt T.root t) (fits : ∀ q ∈ Q, ¬T.straddles y q.label)
    (cross : ∀ q ∈ Q, crosses h q) :
    ∑ q ∈ Q, T.rounded.height q.label ≤ error D := by
  classical
  let near : Fin (stages D) → ℤ := fun i => T.position i.val t
  let jobs (r : Home D) := Q.filter fun q => h.home q.label = r
  let load (r : Home D) := ∑ q ∈ jobs r, T.envelopes.height q.label
  have he : ∑ r, load r = ∑ q ∈ Q, T.envelopes.height q.label := by
    simp only [load,jobs,sum_filter]
    rw [sum_comm]
    simp
  have hd := T.large
  have hb := base_large hd
  have hp : stages D ≤ base D := (Nat.le_self_pow (by decide : 6 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 10^6))
  have hs : 8 ≤ base D := by omega
  apply le_trans (b := ∑ q ∈ Q, T.envelopes.height q.label)
    (sum_le_sum fun q _ => le_mul_of_one_le_left (T.rounded.pos q.label).le (enlargement_ge D))
  rw [← he]
  apply Reserve.Boundary.loss hs hp near load
  · intro r
    refine h.row_load _ ((filter_subset _ _).trans hq) (r := (serial D r).val) ?_
      (fun q hm => fits q (mem_filter.mp hm).1)
    intro q hm
    rw [← (mem_filter.mp hm).2,h.home_index]
  · intro r hr
    have hn : (jobs r).Nonempty := by
      by_contra hn
      simp only [load,not_nonempty_iff_eq_empty.mp hn,sum_empty,lt_self_iff_false] at hr
    obtain ⟨q,hq'⟩ := hn
    obtain ⟨hm,heq⟩ := mem_filter.mp hq'
    obtain ⟨hv,ht⟩ := ranked_valid (hq hm)
    obtain ⟨d,hde,s,u,b,h₁,h₂,h₃,h₄⟩ := cross q hm
    rw [heq] at h₃ h₄
    have h₅ : T.position d t ≤ T.position d s + 2 := hv.axis_bound hde ht h₁
    have h₆ : T.position d u ≤ T.position d t + 2 := hv.axis_bound hde h₂ ht
    refine ⟨⟨d,hde.trans_lt hv.1⟩,b,T.position d t - 2,T.position d t + 2,?_⟩
    change T.position d t - 2 ≤ T.position d t ∧ T.position d t ≤ T.position d t + 2 ∧ _
    omega

end DSA.Parameters.Trial
