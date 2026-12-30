/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectCall

@[expose] public section

namespace DSA.Project
open Finset
open scoped Classical
noncomputable section

/-! The grid is left intact in the initial pass. All reservations
of large requests are therefore given the same addresses in each
time part, even if they cross many cuts. -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι} {p : Params}
  {D : Layout X p} {z : ι → ℚ} {F A B T K : Finset Seg} {R I J : Seg}
variable {y : ι → ℝ} {H : ℝ} {S : Finset Seg}

def large (X : Instance ι) (p : Params) := univ.filter (fun i => p.η < X.height i)

omit [DecidableEq ι] in
theorem mem_large {i : ι} : i ∈ large X p ↔ p.η < X.height i := by simp [large]

def crossed (F : Finset Seg) (C : Finset ℚ) : Finset Seg :=
  C.biUnion fun x => F.filter (fun I => inside I x)

theorem crossed_sub (F : Finset Seg) (C : Finset ℚ) : crossed F C ⊆ F := by
  intro I hi
  obtain ⟨_,_,hi⟩ := mem_biUnion.mp hi
  exact (mem_filter.mp hi).1

theorem crossed_count {C : Finset ℚ} {q : ℕ} (h : ∀ x, depth F x ≤ q) :
    (crossed F C).card ≤ q * C.card := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _x ∈ C, q := by
      refine sum_le_sum fun x _ => le_trans (card_le_card ?_) (h x)
      intro I hi
      obtain ⟨hi,hx⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi,hx.1.le,hx.2⟩
    _ = _ := by simp [mul_comm]

namespace Frame
variable (Q : Frame X p y H)

def f (p : Params) (x : ℚ) := p.stretch (p.q+1)*x
def anchor (i : ι) := f p (Q.addr i).1
def root : Seg := (0,Q.U)
def zone : Seg := (0,f p Q.U)
def cost := ((p.q:ℚ)+2)*p.b*Q.U + p.b

omit [Fintype ι] [DecidableEq ι] in
theorem proper_root : Proper Q.root := lt_of_lt_of_le zero_lt_one Q.one

omit [Fintype ι] [DecidableEq ι] in
theorem root_width : width Q.root = Q.U := sub_zero _

theorem mono (p : Params) : Monotone (f p) :=
  fun _ _ h => mul_le_mul_of_nonneg_left h (zero_le_one.trans (p.stretch_one _))

omit [Fintype ι] [DecidableEq ι] in
theorem site (hi : Contains Q.root I) : Contains Q.zone (mapped (f p) I) := by
  refine ⟨?_,mono p hi.2⟩
  have hh := mono p hi.1
  simpa [f,root,zone,mapped] using hh

theorem rise (p : Params) (I : Seg) :
    width (mapped (f p) I) = p.stretch (p.q+1)*width I := (mul_sub ..).symm

omit [Fintype ι] [DecidableEq ι] in
theorem guard {C : Finset ℚ} (ht : Tiling Q.root C T) (hg : Q.grid ⊆ C)
    {i : ι} (hi : p.η < X.height i) (hI : I ∈ T) (ho : Overlap (Q.addr i) I) :
    Contains (Q.addr i) I := by
  have hh (x : ℚ) (hx : x = (Q.addr i).1 ∨ x = (Q.addr i).2) : ¬ inside I x := by
    rcases Q.wall i hi _ hx with h|h
    · exact ht.clean _ hI _ (hg h)
    exact fun h' => h'.2.not_ge (h ▸ (ht.sub _ hI).2)
  exact ho.contains (fun ha => ha.elim (hh _ (.inl rfl)) (hh _ (.inr rfl)))

omit [Fintype ι] [DecidableEq ι] in
theorem count_root (hv : Valid F Q.root.1 Q.root.2 p.q)
    (hp : Protected F (crossed F Q.grid) A B Q.root.1 Q.root.2 p.q p.r p.b)
    (ht : Tiling Q.root (Q.grid ∪ endpoints A) T) : T.card * p.budget p.q ≤ p.N := by
  have hs : (crossed F Q.grid).card ≤ p.q*p.G :=
    (crossed_count hv.2).trans (Nat.mul_le_mul_left _ Q.count)
  have hc : A.card ≤ p.q*p.G*p.C^p.q := hp.count.trans (Nat.mul_le_mul_right _ hs)
  have h1 := (card_union_le Q.grid (endpoints A)).trans (Nat.add_le_add Q.count (endpoints_size A))
  apply Nat.mul_le_mul_right
  have hh := ht.count
  have hg := p.Gp
  rw [show 2*p.q*p.G*p.C^p.q = 2*(p.q*p.G*p.C^p.q) by ring]
  omega

omit [Fintype ι] [DecidableEq ι] in
theorem loss_root {C : Finset ℚ} (ht : Tiling Q.root C T)
    (hn : T.card*p.budget p.q ≤ p.N) :
    (∑ I ∈ T, p.loss p.q I) + p.b*width Q.root ≤ Q.cost := by
  have ht' : (T.card:ℚ)*p.budget p.q ≤ p.N := by exact_mod_cast hn
  have h1 := mul_le_mul_of_nonneg_right ht' p.tip_pos.le
  have he : (p.N:ℚ)*p.tip = p.b :=
    mul_div_cancel₀ _ (Nat.cast_pos.mpr p.Np).ne'
  simp only [Params.loss,sum_add_distrib,← mul_sum,ht.widths,Q.root_width,sum_const,
    nsmul_eq_mul,cost]
  linarith

theorem original (L : Family Q.toLayout) (A : Finset Seg) :
    Plan X p Q.anchor Q.zone (bill X (large X p ∪ L.jobs A)) 0 0
      (singles Q.toLayout (f p) (large X p ∪ L.jobs A)) := by
  have hm (i : ι) (hi : i ∈ large X p ∪ L.jobs A) : p.h < X.height i := by
    rcases mem_union.mp hi with hl|hm
    · exact p.hη.trans_lt (mem_large.mp hl)
    exact (L.middle i (mem_filter.mp hm).1).1
  refine singles_plan Q.toLayout (mono p) hm ?_ (fun _ _ _ => rfl)
    (fun i _ => Q.site (Q.inRange i))
  intro i _
  rw [rise]
  exact (Q.size i).trans (le_mul_of_one_le_left (Q.toLayout.proper i).width.le
    (p.stretch_one _))

end Frame

namespace Frame
variable (Q : Frame X p y H) (L : Family Q.toLayout)

theorem initial_tiles
    (hv : Valid F Q.root.1 Q.root.2 p.q)
    (ht : Tiling Q.root (Q.grid ∪ endpoints A) T) :
    ∃ E, Plan X p Q.anchor Q.zone
      (fun i => bill X (large X p ∪ L.jobs A) i + L.parts (F \ (A ∪ B)) T i)
      (∑ _I ∈ T, p.budget p.q) (∑ I ∈ T, p.loss p.q I) E ∧
      singles Q.toLayout (f p) (large X p ∪ L.jobs A) ⊆ E := by
  refine L.join_tiles ht (Subset.refl _) (mono p) (fun I hi => Q.site (ht.sub _ hi))
    (Q.original L A) ?_ ?_ ?_
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · have h := mem_large.mp hi
      exact ⟨p.hη.trans_lt h,fun hj => h.not_ge (L.middle i (mem_filter.mp hj).1).2⟩
    obtain ⟨hi,hj⟩ := mem_filter.mp hi
    exact ⟨(L.middle _ hi).1,fun hg =>
      (mem_sdiff.mp (mem_filter.mp hg).2).2 (mem_union_left _ hj)⟩
  · intro i hi I hI ho
    rcases mem_union.mp hi with hi|hi
    · exact Q.guard ht subset_union_left (mem_large.mp hi) hI ho
    have hh := (mem_filter.mp hi).2
    exact ht.fixed hI (mem_union_right _ (left_endpoint hh))
      (mem_union_right _ (right_endpoint hh)) ho
  intro I hI
  have hh := within_valid (hv.subset (show F \ (A ∪ B) ⊆ F from sdiff_subset)) I
  have he : mapped (f p) I = span (f p I.1) (p.stretch (p.q+1)*width I) := by
    refine Prod.ext rfl ?_
    dsimp [mapped,f,span,width]
    ring
  rw [he]
  exact L.call Q.anchor p.q I _ (ht.valid _ hI) hh hh.2 _

theorem initial (hv : Valid F Q.root.1 Q.root.2 p.q) :
    ∃ E, Plan X p Q.anchor Q.zone
      (fun i => bill X (large X p) i + L.ask F Q.root i) p.N Q.cost E ∧
    (∀ i ∈ large X p, solo Q.toLayout (f p) i ∈ E) := by
  obtain ⟨A,B,hp⟩ := hv.protect (le_of_lt Q.proper_root)
    (crossed_sub F Q.grid) p.hq p.bp p.rb
  obtain ⟨T,ht⟩ := tiles Q.proper_root (Q.grid ∪ endpoints A)
  obtain ⟨E,hE,hlarge⟩ := Q.initial_tiles (B := B) L hv ht
  have hn := Q.count_root hv hp ht
  have hb (t) : mass X (L.pay B) t ≤ p.b*width Q.root :=
    (L.pay_mass B (fun _ hi => hv.proper (hp.loss hi)) t).trans hp.cost
  have h := hE.charge (L.pay_nonneg B) hb
  have hc : ∀ I ∈ F \ (A ∪ B), ∀ x ∈ Q.grid ∪ endpoints A, ¬ inside I x := by
    intro I hi x hx
    rcases mem_union.mp hx with hx|hx
    · intro hi'
      obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
      exact hj (mem_union_left _ (hp.starts
        (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hi,hi'⟩⟩)))
    exact hp.clean hi hx
  have he (i) : bill X (large X p) i + L.ask F Q.root i =
      bill X (large X p ∪ L.jobs A) i + L.parts (F \ (A ∪ B)) T i + L.pay B i := by
    have he : bill X (large X p ∪ L.jobs A) i = bill X (large X p) i + L.pay A i := by
      by_cases hl : i ∈ large X p
      · have hm : i ∉ L.jobs A := fun h =>
          (mem_large.mp hl).not_ge (L.middle _ (mem_filter.mp h).1).2
        simp [bill,Family.pay,hl,hm]
      simp [bill,Family.pay,hl]
    rw [he,L.split_loss hp.fixed hp.loss hp.disjoint,L.split_tiles ht
      (fun _ hi => hv.contains (mem_sdiff.mp hi).1) hc]
    unfold Family.parts
    ring
  rw [← funext he,sum_const,smul_eq_mul] at h
  refine ⟨E,h.mono (Contains.refl _) hn (Q.loss_root ht hn),?_⟩
  intro i hi
  exact hlarge (mem_biUnion.mpr ⟨i,mem_union_left _ hi,mem_singleton_self _⟩)

end Frame

end
end DSA.Project
