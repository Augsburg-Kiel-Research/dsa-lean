/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectPrivate

@[expose] public section

namespace DSA.Project
open Finset
open scoped Classical
noncomputable section

/-! The uncovered tiles of one call share a single room. Membership
of a whole medium request in two disjoint tiles is impossible. -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι} {p : Params}
  {D : Layout X p} {z : ι → ℚ} {F A B T K : Finset Seg} {R I J : Seg}

variable {C : Finset ℚ}

def total (K : Finset Seg) := ∑ I ∈ K, width I

theorem total_nonneg (ht : Tiling R C T) (hk : K ⊆ T) : 0 ≤ total K :=
  sum_nonneg fun _ hi => (ht.valid _ (hk hi)).width.le

theorem total_split (ht : Tiling R C T) (hk : K ⊆ T) :
    total K + total (T \ K) = width R := by rw [add_comm,total,total,sum_sdiff hk,ht.widths]

namespace Family
variable (L : Family D)

def parts (F K : Finset Seg) (i : ι) := ∑ I ∈ K, L.ask (within F I) I i

omit [Fintype ι] in
theorem parts_nonneg (ht : Tiling R C T) (hk : K ⊆ T) (F : Finset Seg) (i : ι) :
    0 ≤ L.parts F K i := sum_nonneg fun _ hi => L.ask_nonneg _ (ht.valid _ (hk hi)) _

omit [Fintype ι] in
theorem parts_pos {i : ι} (hi : 0 < L.parts F K i) :
    ∃ I ∈ K, 0 < L.ask (within F I) I i := by
  by_contra! h
  exact hi.not_ge (sum_nonpos fun _ hj => h _ hj)

omit [Fintype ι] in
theorem parts_whole (ht : Tiling R C T) (hk : K ⊆ T) {i : ι}
    (hi : 0 < L.parts F K i) (hm : p.h < X.height i) :
    D.addr i ∈ F ∧ L.parts F K i = X.height i := by
  obtain ⟨I,hI,hg⟩ := L.parts_pos hi
  obtain ⟨hh,he⟩ := L.ask_whole hm hg
  have ha := (mem_filter.mp hh).2
  refine ⟨within_sub _ _ ha,?_⟩
  rw [parts,sum_eq_single_of_mem I hI,he]
  intro J hJ hn
  by_contra hx
  have hh := lt_of_le_of_ne (L.ask_nonneg (within F J) (ht.valid _ (hk hJ)) i) (Ne.symm hx)
  have hc := (mem_filter.mp (L.ask_whole hm hh).1).2
  have h1 := (ht.dis J (hk hJ) I (hk hI) hn).sub (within_fits _ _ _ hc)
  exact (h1.symm.sub (within_fits _ _ _ ha)).no ⟨D.proper i,D.proper i⟩

theorem parts_load (ht : Tiling R C T) (hk : K ⊆ T) (F : Finset Seg) (t : ℚ) :
    mass X (L.parts F K) t ≤ total K := by
  unfold parts
  rw [mass_sum]
  exact sum_le_sum fun I hi => L.ask_load (within_fits _ _) (ht.valid _ (hk hi)) _

theorem room_plan (ht : Tiling R C T) (hk : K ⊆ T)
    (hf : ∀ I ∈ F, width I ≤ p.η*width R) (hw : p.b / p.N ≤ width R)
    (a : ℚ) (z : ι → ℚ) : ∃ E, Plan X p z
      (span a ((1+p.b)*(total K+p.b*width R))) (L.parts F K) 1 0 E := by
  by_cases hn : ∃ i, 0 < L.parts F K i
  · have hs (i : ι) (hi : 0 < L.parts F K i) : X.height i ≤ p.η := by
      obtain ⟨I,hI,hg⟩ := L.parts_pos hi
      exact (L.tile_pay (ht.valid _ (hk hI)) hg).2
    have hp : 0 < width R := (div_pos p.bp (Nat.cast_pos.mpr p.Np)).trans_le hw
    have hV := total_nonneg ht hk
    have hW : 0 < (1+p.b)*(total K+p.b*width R) :=
      mul_pos (add_pos zero_lt_one p.bp) (add_pos_of_nonneg_of_pos hV (mul_pos p.bp hp))
    let e : Entry ι := ⟨span a ((1+p.b)*(total K+p.b*width R)),L.parts F K,True⟩
    have he : e.Good X p z := by
      refine ⟨sub_pos.mp ?_,hn,L.parts_nonneg ht hk _,
        fun _ hm hi => (L.parts_whole ht hk hi hm).2,
        fun _ hm hi => (hm.not_ge (hs _ hi)).elim,fun h => (h trivial).elim,
        fun _ => ⟨width R,total K,hw,hV,?_,?_,hs,L.parts_load ht hk _⟩⟩
      · simpa [e,span] using hW
      · exact (span_width _ _).ge
      intro i hm hi
      exact (D.size i).trans (hf _ (L.parts_whole ht hk hi hm).1)
    exact ⟨{e},Plan.one he (Contains.refl _) (fun _ => le_rfl)⟩
  push Not at hn
  exact ⟨∅,Plan.none (L.parts_nonneg ht hk _) (fun t => sum_nonpos fun i _ => hn i)⟩

end Family

end
end DSA.Project
