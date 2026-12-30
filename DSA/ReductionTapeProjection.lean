/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReductionTapeCatalog

/-!
# The nominal records returned by the machine

The catalog identifies each position of the constructed list with
one nominal object. Transporting the comparison across this bijection
preserves the peak and preserves every feasible packing height.
-/

@[expose] public section

namespace DSA.Reduction

open Finset Box Box.Ordinary Parameters Parameters.Trial Machine Machine.SweepTape

variable {n m : ℕ} {γ : Type} {X : Instance (Fin n)} {Y : Instance γ} {ε : ℚ}

theorem relabel_fits (e : Fin m ≃ γ) {y : γ → ℝ} {C : ℝ} (h : Y.Fits y C) :
    (relabel Y e).Fits (y ∘ e) C :=
  ⟨h.nonneg,fun i => h.bottom (e i),fun i => h.top (e i),
    fun i j hn hm => h.sep (e i) (e j) (e.injective.ne hn) hm⟩

theorem relabel_peak [Fintype γ] (Y : Instance γ) (e : Fin m ≃ γ) :
    (relabel Y e).peak ≤ Y.peak := by
  apply Instance.peak_le
  intro t
  apply le_trans _ (Y.load_le_peak t)
  rw [load_eq,load_eq Y,Availability.load,Availability.load]
  apply le_of_eq
  exact Fintype.sum_equiv e _ _ fun _ => rfl

structure PacketSpec (X : Instance (Fin n)) (ε : ℚ) (P : Projection n) : Prop where
  positive : 0 < P.m
  count : P.m ≤ n
  minimum : ∀ i, tiny (Sweep.D (ε/8)) ≤ P.Z.height i
  peak : P.Z.peak ≤ 1 + 6*tau (Sweep.D (ε/8))
  expansion : Sweep.Expansion X P.Z (1+tau (Sweep.D (ε/8))) P.owner P.offset
  comparison : ∀ H, X.Feasible H → P.Z.Feasible ((1+(ε:ℝ)/8)*H)

variable [Nonempty (Fin n)] [Fintype γ]

theorem catalog_projection (hm : NominalComparison) (hε : 0 < ε) (h1 : ε ≤ 1)
    (hp : X.peak = 1)
    (hc : Compressed X (tau (Sweep.D (ε/8))) (small X (Sweep.D (ε/8))) Y)
    (l : Box.Layout X (tau (Sweep.D (ε/8))) (small X (Sweep.D (ε/8))) Y)
    {bs : List Block} (C : Catalog Y (subtag (small X (Sweep.D (ε/8)))) l.host l.offset bs) :
    PacketSpec X ε (nominalCatalog l C).projection := by
  let e := (nominalCatalog l C).index
  have he := Fintype.card_congr e
  rw [Fintype.card_fin] at he
  have hd := precision_large hε
  refine ⟨?_,?_,?_,?_,expansion_relabel (expansion l hd) e,?_⟩
  · obtain ⟨i⟩ := ‹Nonempty (Fin n)›
    exact Nat.zero_lt_of_lt (e.symm (host l i)).isLt
  · exact he.le.trans ((cardinality hc).trans (Fintype.card_fin n).le)
  · exact fun i => minimum hc hd (e i)
  · exact (relabel_peak _ e).trans (peak hc hp.le)
  · intro H hf
    obtain ⟨C,y,hy,hu⟩ := hm X Y hε h1 hp hc
    exact ⟨y ∘ e,(relabel_fits e hy).mono (hu H hf)⟩

theorem assemble_spec {g : TinySolver} (hg : TinySpec g) (hm : NominalComparison)
    (hε : 0 < ε) (h1 : ε ≤ 1) (hp : X.peak = 1) :
    ∃ P : Projection n, assemble g (tau (Sweep.D (ε/8)),Machine.rows X) = P.packet ∧
      PacketSpec X ε P := by
  let D := Sweep.D (ε/8)
  let J := small X D
  let Z := restrictTo X J
  have hd := precision_large hε
  have hs : ∀ i, Z.height i ≤ tau D ^ 40 :=
    fun i => (mem_small.mp i.property).trans_eq (by simp [tiny,tinyDen,tau])
  obtain ⟨β,hβ,W,f,u,hc,he,⟨C⟩⟩ := hg Z (subtag J) (ordered J) (tau D)
    (tau_pos hd) (tau_small hd) ((restricted_peak X J).trans hp.le) hs
    (ordered_nodup _) (ordered_all _)
  let l := liftLayout he
  refine ⟨(nominalCatalog l C).projection,?_,catalog_projection hm hε h1 hp (liftCompressed hc he) l C⟩
  simp only [SweepTape.assemble,show (Machine.rows X).length = n by simp [Machine.rows],tiny_filter]
  exact (nominalCatalog l C).collect_eq

end DSA.Reduction
