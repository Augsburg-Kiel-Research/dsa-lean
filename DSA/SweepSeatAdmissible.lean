/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepSeatFinal
public import DSA.AddressLayout

@[expose] public section

/-!
# Acceptance from the ranked comparison

The numerical sweep labels may be any enumeration of all the objects.
Every arrival occurs at an elementary slot of the original instance.
A test at the most recent arrival bounds the load at any later rational
time until the next arrival.
-/
namespace DSA.Parameters.Trial
open Finset DSA.Time DSA.Address

variable {ι γ κ : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} [Fintype γ] {g : Ranked ι → Choice D} {a x : ι → Choice D}
    {f : γ → Dest D} {Y : Instance γ}

theorem GridPlacement.pairs (h : T.GridPlacement g a)
    (hc : Box.Compressed (T.tinyFamily T.root) (tau D) univ Y) (hf : T.Located g Y x f)
    (i j : T.Object γ) (hn : i ≠ j) (hm : (T.objects Y).Meet i j) :
    ok (T.location a x f i) (T.location a x f j) := by
  let Z := T.objects Y
  rcases le_total (Z.start i) (Z.start j) with he | he
  · exact h.compatible_objects hf (object_starts hc j) i j hn ⟨he,hm.2⟩ (Z.active_start j)
  · exact h.compatible_objects hf (object_starts hc i) i j hn (Z.active_start i) ⟨he,hm.1⟩

theorem GridPlacement.limits (h : T.GridPlacement g a)
    (hc : Box.Compressed (T.tinyFamily T.root) (tau D) univ Y) (hf : T.Located g Y x f)
    (t : ℚ) (c : Shared D) :
    ∑ i ∈ (T.objects Y).live t,
      (if T.location a x f i = .inl c then (T.objects Y).height i else 0) ≤ budget c := by
  let Z := T.objects Y
  by_cases hn : (Z.live t).Nonempty
  · obtain ⟨i,hi,hl⟩ := exists_max_image (Z.live t) Z.start hn
    refine le_trans ?_ (h.load_objects hc.height hf (object_starts hc i) c)
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      exact Z.mem_live.mpr ⟨hl j hj,(Z.mem_live.mp hi).1.trans_lt (Z.mem_live.mp hj).2⟩
    · intro j _ _
      split
      · exact (Z.pos j).le
      · exact le_rfl
  · rw [show (T.objects Y).live t = ∅ from not_nonempty_iff_eq_empty.mp hn,sum_empty]
    exact budget_nonneg T.large c

theorem GridPlacement.admissible (h : T.GridPlacement g a)
    (hc : Box.Compressed (T.tinyFamily T.root) (tau D) univ Y) :
    ∃ z, (layout T.large (T.objects Y)).Admissible (T.objects Y) (cap D) z := by
  obtain ⟨x,f,hf⟩ := h.located hc
  exact ⟨_,Address.admissible T.large _ _ (h.eligible_objects hc.height hf)
    (h.pairs hc hf) (h.limits hc hf)⟩

def relabel (Z : Instance γ) (e : κ ≃ γ) : Instance κ :=
  ⟨Z.start ∘ e,Z.stop ∘ e,Z.height ∘ e,fun i => Z.valid (e i),fun i => Z.pos (e i)⟩

omit [Fintype γ] [Fintype ι] in
theorem expansion_relabel {Z : Instance γ} {scale : ℚ} {owner : ι → γ} {offset : ι → ℚ}
    (h : Sweep.Expansion X Z scale owner offset) (e : κ ≃ γ) :
    Sweep.Expansion X (relabel Z e) scale (e.symm ∘ owner) offset := by
  refine ⟨h.nonneg,?_,?_,?_⟩
  · intro i t hi
    change Z.Active (e (e.symm (owner i))) t
    rw [Equiv.apply_symm_apply]
    exact h.contain _ _ hi
  · intro i
    simpa [relabel] using h.range i
  · exact fun i j hn hm he => h.sep _ _ hn hm (e.symm.injective he)

theorem GridPlacement.relabel_admissible [Fintype κ] (h : T.GridPlacement g a)
    (hc : Box.Compressed (T.tinyFamily T.root) (tau D) univ Y) (e : κ ≃ T.Object γ) :
    ∃ z, (layout T.large (relabel (T.objects Y) e)).Admissible
      (relabel (T.objects Y) e) (cap D) z := by
  obtain ⟨x,f,hf⟩ := h.located hc
  refine ⟨_,Address.admissible T.large _ (T.location a x f ∘ e)
    (fun i => h.eligible_objects hc.height hf (e i))
    (fun i j hn hm => h.pairs hc hf _ _ (e.injective.ne hn) hm) ?_⟩
  intro t c
  apply le_trans _ (h.limits hc hf t c)
  rw [Instance.live,Instance.live,sum_filter,sum_filter]
  apply le_of_eq
  apply Fintype.sum_equiv e
  exact fun _ => rfl

end DSA.Parameters.Trial
