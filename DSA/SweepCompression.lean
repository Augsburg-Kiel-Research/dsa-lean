/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepCatalogJoin

@[expose] public section

/-!
# From a tiny-request routine to a complete trial

Labels for the mathematical comparison distinguish the two groups of
individual requests. The machine retains all individuals together in
input order. The bijection below identifies these two representations.
-/
namespace DSA.Machine.SweepTape

open DSA.Parameters DSA.Parameters.Trial
open Finset

variable {n : ℕ} {γ : Type} {X : Instance (Fin n)} {D : ℕ} {ε H : ℚ}
    {T : Parameters.Trial X D H} {Y : Instance γ}

def regroup (T : Parameters.Trial X D H) : γ ⊕ ↥(Big T) ≃ T.Object γ where
  toFun
    | .inl b => .inr (.inr b)
    | .inr i =>
      if hi : i.val ∈ T.root.jobs then .inr (.inl ⟨i.val,mem_filter.mpr
        ⟨hi,fun hh => mem_compl.mp i.property (mem_filter.mpr ⟨hi,hh⟩)⟩⟩)
      else .inl ⟨i.val,(T.mem_largeJobs _).mpr hi⟩
  invFun
    | .inl i => .inr ⟨i.val,mem_compl.mpr fun h =>
        (T.mem_largeJobs _).mp i.property (mem_filter.mp h).1⟩
    | .inr (.inl i) => .inr ⟨i.val,mem_compl.mpr fun h =>
        (mem_filter.mp i.property).2 (mem_filter.mp h).2⟩
    | .inr (.inr b) => .inl b
  left_inv := by
    rintro (b|i)
    · rfl
    · by_cases hi : i.val ∈ T.root.jobs <;> simp [hi]
  right_inv := by
    rintro (i|i|b)
    · simp [(T.mem_largeJobs _).mp i.property]
    · simp [(mem_filter.mp i.property).1]
    · rfl

theorem combined_eq {m : ℕ} (e : Fin m ≃ γ ⊕ ↥(Big T)) :
    relabel (combined T Y) e = relabel (T.objects Y) (e.trans (regroup T)) := by
  have he (j : γ ⊕ ↥(Big T)) :
      ((combined T Y).start j,(combined T Y).stop j,(combined T Y).height j) =
      ((T.objects Y).start (regroup T j),(T.objects Y).stop (regroup T j),
        (T.objects Y).height (regroup T j)) := by
    rcases j with b|i
    · rfl
    · simp only [regroup,Equiv.coe_fn_mk]
      split <;> rfl
  unfold relabel
  congr 1
  · exact funext fun i => (Prod.mk.inj (he (e i))).1
  · exact funext fun i => (Prod.mk.inj (Prod.mk.inj (he (e i))).2).1
  · exact funext fun i => (Prod.mk.inj (Prod.mk.inj (he (e i))).2).2

theorem rescale {Z : Instance γ} {h : Fin n → γ} {u : Fin n → ℚ}
    (hex : Sweep.Expansion T.rounded Z (1+tau D) h u) :
    Sweep.Expansion X Z (scale D H * (1+tau D)) h (fun i => scale D H*u i) := by
  have hs := T.scale_pos
  have hc (i : Fin n) : X.height i ≤ scale D H * T.rounded.height i :=
    (div_le_iff₀' hs).mp (T.nominal_bounds i).1
  refine ⟨mul_nonneg hs.le hex.nonneg,hex.contain,?_,?_⟩
  · intro i
    refine ⟨mul_nonneg hs.le (hex.range i).1,?_⟩
    rw [mul_assoc]
    exact (add_le_add_right (hc i) _).trans
      (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hex.range i).2 hs.le)
  · intro i j hn hm he
    rcases hex.sep i j hn hm he with h'|h'
    · exact Or.inl ((add_le_add_right (hc i) _).trans
        (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left h' hs.le))
    · exact Or.inr ((add_le_add_right (hc j) _).trans
        (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left h' hs.le))

variable {T : Parameters.Trial X (Sweep.D ε) H} [Fintype γ]
    {h : ↥(Small T) → γ} {u : ↥(Small T) → ℚ} {bs : List Block}

theorem projection_ready (hε : 0 < ε)
    (hc : Box.Compressed (T.tinyFamily T.root) (tau (Sweep.D ε)) univ Y)
    (hex : Sweep.Expansion (T.tinyFamily T.root) Y (1+tau (Sweep.D ε)) h u)
    (C : Catalog Y (subtag (Small T)) h u bs) :
    T.Prepared ((joinCatalog C).projection.trial hε H) := by
  let e := (joinCatalog C).index
  let Z := relabel (combined T Y) e
  have hZ : Z = relabel (T.objects Y) (e.trans (regroup T)) := combined_eq e
  have ha := error_pos T.large
  have h1 : error (Sweep.D ε) ≤ 1 :=
    (error_le T.large).trans ((Sweep.theta_le hε).1.trans (by norm_num))
  refine ⟨Address.ready (ε := ε) (H := H) T.large X Z
    (expansion_relabel (rescale (combined_expansion hex)) e)
    (Box.Algorithm.smallPack_spec Z ha h1),?_,rfl,Address.shared_count _,?_,?_⟩
  · have hh := Fintype.card_congr (e.trans (regroup T))
    rw [Fintype.card_fin] at hh
    exact hh.le.trans (T.objects_count hc)
  · intro t
    change (Z.live t).card ≤ _
    rw [hZ,relabel_live]
    exact T.objects_live hc _
  · intro g a hg
    change ∃ x, (Address.layout T.large Z).Admissible Z (Address.cap (Sweep.D ε)) x
    rw [hZ]
    exact hg.relabel_admissible hc _

theorem compression {g : TinySolver} (hg : TinySpec g) : CompressionSpec (assemble g) := by
  intro n X ε hε h1 H T
  have hs (i : ↥(Small T)) : (T.tinyFamily T.root).height i ≤ tau (Sweep.D ε)^40 :=
    (small_iff T _).mp i.property
  obtain ⟨γ,hγ,Y,h,u,hc,he,⟨C⟩⟩ := hg (T.tinyFamily T.root) (subtag (Small T))
    (ordered (Small T)) (tau _) (tau_pos T.large) (tau_small T.large)
    T.tiny_peak hs (ordered_nodup _) (ordered_all _)
  refine ⟨(joinCatalog C).projection,?_,projection_ready hε hc he C⟩
  simp only [assemble,show (rows T.rounded).length = n by simp [rows],input_small]
  exact (joinCatalog C).collect_eq

end DSA.Machine.SweepTape
