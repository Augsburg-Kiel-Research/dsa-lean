/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectRoom

@[expose] public section

namespace DSA.Project
open Finset
open scoped Classical
noncomputable section

/-! Place the children together with the private reservations. A child
inside a reservation cannot have any positive gain during its lifetime.
This implication tracks excluded times without storing their union. -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι} {p : Params}
  {D : Layout X p} {z : ι → ℚ} {F A B T K : Finset Seg} {R I J : Seg}

variable {C : Finset ℚ} {S : Seg} {M : Finset ι} {f : ℚ → ℚ}

omit [DecidableEq ι] in
theorem Plan.append {a b : ι → ℚ} {E G : Finset (Entry ι)}
    {n m : ℕ} {u v w x : ℚ} (h : Plan X p z (span x u) a n w E)
    {c : ℚ} (g : Plan X p z (span (x+u) v) b m c G) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Plan X p z (span x (u+v)) (fun i => a i + b i) (n+m) (w+c) (E ∪ G) := by
  have h1 : Contains (span x (u+v)) (span x u) := by
    exact ⟨le_rfl,by dsimp [span]; linarith⟩
  have h2 : Contains (span x (u+v)) (span (x+u) v) := by
    constructor <;> dsimp [span] <;> linarith
  apply (h.mono h1 le_rfl le_rfl).join (g.mono h2 le_rfl le_rfl)
  intro e he a ha _ _ _
  exact .inl ((h.site _ he).2.trans (g.site _ ha).1)

theorem Family.join_tiles (L : Family D)
    (ht : Tiling R C T) (hk : K ⊆ T) (hf : Monotone f)
    (hs : ∀ I ∈ K, Contains S (mapped f I))
    (hfix : Plan X p z S (bill X M) 0 0 (singles D f M))
    (hm : ∀ i ∈ M, p.h < X.height i ∧ i ∉ L.jobs F)
    (hw : ∀ i ∈ M, ∀ I ∈ K, Overlap (D.addr i) I → Contains (D.addr i) I)
    {n : Seg → ℕ} {u : Seg → ℚ}
    (hch : ∀ I ∈ K, ∃ E, Plan X p z (mapped f I) (L.ask (within F I) I) (n I) (u I) E) :
    ∃ E, Plan X p z S (fun i => bill X M i + L.parts F K i)
      (∑ I ∈ K, n I) (∑ I ∈ K, u I) E ∧ singles D f M ⊆ E := by
  choose! E hE using hch
  have hsib : ∀ I ∈ K, ∀ J ∈ K, I ≠ J → ∀ e ∈ E I, ∀ g ∈ E J, e.Clear X g := by
    intro I hi J hj hn e he g hg _ _ _
    have hh := (ht.dis I (hk hi) J (hk hj) hn).mapped hf
    exact (((hh.sub ((hE I hi).site e he)).symm).sub ((hE J hj).site g hg)).symm
  have hG := Plan.joinAll (fun I hi => (hE I hi).mono (hs I hi) le_rfl le_rfl) hsib
  have hh : ∀ e ∈ singles D f M, ∀ g ∈ K.biUnion E, e.Clear X g := by
    intro e he g hg t he' hg'
    obtain ⟨i,hi,rfl⟩ := mem_singles he
    obtain ⟨I,hI,hg⟩ := mem_biUnion.mp hg
    by_cases hd : Apart (D.addr i) I
    · exact (((hd.mapped hf).symm).sub ((hE _ hI).site _ hg)).symm
    have hc := hw _ hi _ hI (not_apart hd)
    obtain ⟨j,hj,hpos⟩ := hg'
    have hpay := hpos.trans_le ((hE _ hI).gain_sub hg j)
    have hne : i ≠ j := by
      rintro rfl
      obtain ⟨h0,h1⟩ := mem_filter.mp (L.ask_whole (hm _ hi).1 hpay).1
      exact (hm _ hi).2 (mem_filter.mpr ⟨h0,within_sub _ _ h1⟩)
    have hop := (L.tile_pay (ht.valid _ (hk hI)) hpay).1.symm.sub hc
    exact ((D.sep _ _ hne (X.meet_of_active (solo_busy he') hj)).no hop).elim
  have h := hfix.join hG hh
  rw [zero_add,zero_add] at h
  exact ⟨_,h,subset_union_left⟩

def spread (a s : ℚ) (K : Finset Seg) (x : ℚ) := a + s*compact K x

theorem spread_mono (a : ℚ) (K : Finset Seg) {s : ℚ} (hs : 1 ≤ s) :
    Monotone (spread a s K) := by
  intro x y h
  exact add_le_add_right (mul_le_mul_of_nonneg_left (compact_mono K h) (by linarith)) _

theorem spread_inside (ht : Tiling R C T) (hk : K ⊆ T) (a : ℚ) {s : ℚ} (hs : 1 ≤ s)
    (J : Seg) : Contains (span a (s*total K)) (mapped (spread a s K) J) := by
  have h0 : 0 ≤ s := by linarith
  exact ⟨le_add_of_nonneg_right (mul_nonneg h0 (compact_lower ht hk _)),
    add_le_add_right (mul_le_mul_of_nonneg_left (compact_upper _ _) h0) _⟩

theorem spread_width {K : Finset Seg} (a s : ℚ) (he : compact K J.2 - compact K J.1 = width J) :
    width (mapped (spread a s K) J) = s*width J := by
  simp only [mapped,width,spread] at *
  rw [← he]
  ring

theorem spread_tile (ht : Tiling R C T) (hk : K ⊆ T) (a s : ℚ) (hi : I ∈ K) :
    mapped (spread a s K) I = span (spread a s K I.1) (s*width I) := by
  have h := spread_width a s (ht.compact_tile hk hi)
  simp only [width,mapped] at h
  exact Prod.ext rfl (by dsimp [mapped,span,width]; linarith)

end
end DSA.Project
