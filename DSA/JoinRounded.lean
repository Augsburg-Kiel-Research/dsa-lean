/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinCertificate
public import DSA.BatchSearch

@[expose] public section

/-!
# The upper integer instance in normalized units

The queue labels still work after batching and rounding. An
expansion preserves a lower bound on every simultaneous load.
The matching upper bound keeps the peak below two.
-/
namespace DSA.Join.BatchPair
open Finset Batch
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {X : Instance ι} {Y : Instance κ}

theorem expansion_peak {f : ι → κ} {z : ι → ℚ} (h : Sweep.Expansion X Y 1 f z) :
    X.peak ≤ Y.peak := by
  apply X.peak_le
  intro t
  apply le_trans _ (Y.load_le_peak t)
  have hm : Set.MapsTo f (X.live t : Set ι) (Y.live t : Set κ) :=
    fun i hi => Y.mem_live.mpr (h.contain _ _ (X.mem_live.mp hi))
  unfold Instance.load
  rw [← sum_fiberwise_of_maps_to hm X.height]
  apply sum_le_sum
  intro j _
  suffices hh : ∀ s : Finset ι, (∀ i ∈ s, X.Active i t ∧ f i = j) →
      ∀ u : ℚ, 0 ≤ u → (∀ i ∈ s, z i + X.height i ≤ u) → ∑ i ∈ s, X.height i ≤ u by
    refine hh _ (fun i hi => ⟨X.mem_live.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
      _ (Y.pos j).le (fun i hi => ?_)
    simpa [(mem_filter.mp hi).2] using (h.range i).2
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs u hu ht
    by_cases hn : s.Nonempty
    · obtain ⟨i,hi,hx⟩ := exists_max_image s z hn
      rw [← sum_erase_add _ _ hi]
      apply le_trans _ (ht i hi)
      apply add_le_add_left
      apply ih _ (erase_ssubset hi) (fun k hk => hs _ (mem_of_mem_erase hk)) _ (h.range i).1
      intro k hk
      obtain ⟨he,hk⟩ := mem_erase.mp hk
      exact (h.sep k i he (X.meet_of_active (hs _ hk).1 (hs _ hi).1)
        ((hs _ hk).2.trans (hs _ hi).2.symm)).resolve_right
        (not_le.mpr ((hx _ hk).trans_lt (lt_add_of_pos_right _ (X.pos i))))
    · simpa [not_nonempty_iff_eq_empty.mp hn] using hu

variable [DecidableEq ι] {p : Params} (R : Queues X p κ)

def tag : R.family.Object → κ := Sum.elim (fun i => R.tag i.val) Sigma.fst

theorem ordered (hc : Queue.Compatible X R.tag) : Queue.Compatible R.family.objects (tag R) := by
  have hn (i : {i // i ∉ small p X}) (b : R.family.Label) : R.tag i ≠ b.1 := by
    obtain ⟨j,hj,_⟩ := (R.line b.1).hulls.first b.2
    obtain ⟨ht,he⟩ := (R.mem j b.1).mp ((R.line b.1).sub _ _ hj)
    intro hh
    have hu := (hc i j (hh.trans he.symm)).1
    exact i.property (mem_filter.mpr ⟨mem_univ _,hu.le.trans (mem_filter.mp ht).2⟩)
  rintro (i|b) (j|c) he
  · exact hc _ _ he
  · exact (hn i c he).elim
  · exact (hn j b he.symm).elim
  · rcases b with ⟨q,b⟩
    rcases c with ⟨r,c⟩
    change q = r at he
    subst r
    have hh := (R.line q).hulls.ordered
    exact ⟨rfl,fun h => hh.2 (show b ≤ c from not_lt.mp fun hl => h.not_ge (hh.1 hl.le))⟩

def upper := (grid R.family.objects p.g p.gp).scale p.g p.gp

theorem upper_compatible (hc : Queue.Compatible X R.tag) :
    Queue.Compatible (upper R) (tag R) := by
  intro i j he
  obtain ⟨hh,hf⟩ := ordered R hc i j he
  exact ⟨by simp [upper,grid,Instance.resize,units,hh],hf⟩

theorem rounding (i : R.family.Object) : R.family.objects.height i ≤ (upper R).height i ∧
    (upper R).height i ≤ (1+p.a)*R.family.objects.height i := by
  rw [upper,Instance.scale_height]
  refine ⟨by simpa using ((back R.family.objects p.gp).range i).2,?_⟩
  apply (mul_le_mul_of_nonneg_left (increase R.family.objects p.gp p.a p.pos
    (fun j => mul_le_mul_of_nonneg_left (R.large j) p.pos.le) i) p.gp.le).trans
  rw [← mul_assoc,mul_div_cancel₀ _ p.gp.ne']

theorem expand : Sweep.Expansion X (upper R) 1 R.owner R.bottom := by
  have h := R.expansion
  exact ⟨h.nonneg,h.contain,fun i => ⟨(h.range i).1,(h.range i).2.trans
    (mul_le_mul_of_nonneg_left (rounding R _).1 zero_le_one)⟩,h.sep⟩

theorem le_upper : opt X ≤ opt (upper R) := by
  simpa using opt_le (restore zero_lt_one (expand R) (opt_feasible (upper R)))

theorem upper_le (hx : X.peak ≤ 1) : (upper R).peak ≤ 2 := by
  apply Instance.peak_le
  intro t
  have hh : (Fintype.card κ:ℚ)*p.V ≤ p.a/32 := by
    apply (p.qv R.bound).trans
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right p.pos.le p.wl) (by norm_num)
  have hV : (Fintype.card κ:ℝ)*p.V ≤ (p.a:ℝ)/32 := by exact_mod_cast hh
  have ha := Rat.cast_pos (K := ℝ) |>.mpr p.pos
  have ha' : (p.a:ℝ) ≤ 1/100 := by simpa using (Rat.cast_le (K := ℝ)).mpr p.lim
  have ht : (X.load t:ℝ) ≤ 1 := by exact_mod_cast (X.load_le_peak t).trans hx
  have hi := Rat.cast_nonneg (K := ℝ) |>.mpr ((Family.individuals X (small p X)).load_nonneg t)
  have hb := R.family.box_load ha.le t
  have hs : (R.family.objects.load t:ℝ) ≤ (1+(p.a:ℝ))*(1+3/3200) := by
    rw [Family.objects,Box.combine_total,Rat.cast_add]
    have hu : total X (active X (small p X) t)+3*Fintype.card κ*(p.V:ℝ) ≤
        1-((Family.individuals X (small p X)).load t:ℝ)+3/3200 := by
      linarith [Family.parts (X := X) (S := small p X) t]
    linarith [mul_nonneg ha.le hi,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1+(p.a:ℝ))]
  have hh' : R.family.objects.load t ≤ (1+p.a)*(1+3/3200) := by
    apply Rat.cast_le (K := ℝ) |>.mp
    simpa using hs
  have hp := p.pos
  apply le_trans _ (show (1+p.a)*R.family.objects.load t ≤ 2 by
    apply (mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ 1+p.a)).trans
    nlinarith [p.lim])
  rw [Instance.load,Instance.load,mul_sum]
  exact sum_le_sum fun i _ => (rounding R i).2

end DSA.Join.BatchPair
