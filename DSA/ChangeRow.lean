/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangePalette
public import DSA.ChangeCosts

@[expose] public section

/-!
# From one-slot palettes and two-slot budgets to a removable set in one row
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {X : Instance ι} {y : ι → ℝ} {S A : Finset ι}
    {w v : ι → ι → ℝ} {B H : ℝ} {i j : ι}


variable {s b : ℕ} {col : ι → Fin s}

def Single (X : Instance ι) (y : ι → ℝ) (A S : Finset ι) (b : ℕ) :=
  ∀ t, Budget X y (active X A t) (change S) b

def Double (X : Instance ι) (y : ι → ℝ) (A : Finset ι) (w : ι → ι → ℝ) (B : ℝ) :=
  ∀ x z, x ≤ z → Budget X y (view X A x z) w B

theorem Double.single (h : Double X y A (change S) b) : Single X y A S b := by
  intro t
  exact (h t t le_rfl).restrict (fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,Or.inl (mem_filter.mp hi).2⟩) (fun _ _ _ _ _ => le_rfl)

theorem Double.subset {K : Finset ι} (h : Double X y A w B) (hk : K ⊆ A) :
    Double X y K w B := by
  intro x z hx
  exact (h x z hx).restrict (filter_subset_filter _ hk) (fun _ _ _ _ _ => le_rfl)

def charge (s b : ℕ) := (s.log2+2)*(b+1)

structure Row (X : Instance ι) (A S : Finset ι) (col : ι → Fin s)
    (b : ℕ) (T : Table s) : Prop where
  words : T.schedule.words.card ≤ (s+1)^(b+1)
  mixed : ∀ t ∈ T.times, (univ.filter fun c => t ∉ T.pure c).card ≤ b+1
  same : ∀ i ∈ A, ∀ t ∈ T.pure (col i), X.Active i t → T.color (col i) t = bit S i

theorem row (hy : X.Fits y H) (hs : 0 < s) (hc : Spatial A y col)
    (h : Single X y A S b) (times : Finset ℚ) :
    ∃ T : Table s, T.times = times ∧ Row X A S col b T := by
  let p := fun t => Classical.choice
    (palette hy (t := t) (fun i hi => (mem_filter.mp hi).2) (h t))
  let good := fun c => times.filter fun t => ¬ Mixed S (active X A t) col c
  let color := fun c t => paint ((p t).high col c)
  let T : Table s := ⟨hs,times,good,fun _ => filter_subset _ _,color,
    fun c => Classical.choice (runs _ _)⟩
  have hc' (t : ℚ) : Spatial (active X A t) y col :=
    fun i hi j hj => hc i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
  refine ⟨T,rfl,?_,?_,?_⟩
  · apply words_bound
    intro t ht
    apply (p t).permissive (hc' t)
    intro c hn
    exact ((T.runs c).correct t (mem_filter.mpr ⟨ht,hn⟩)).symm
  · intro t ht
    apply le_trans (card_le_card _) ((p t).mixed_count (hc' t))
    intro c hc
    exact mem_filter.mpr ⟨mem_univ _, by_contra fun hn =>
      (mem_filter.mp hc).2 (mem_filter.mpr ⟨ht,hn⟩)⟩
  · intro i hi t ht ha
    exact (p t).high_paint (hc' t) (mem_filter.mpr ⟨hi,ha⟩) (mem_filter.mp ht).2

namespace Row

variable {T : Table s} (r : Row X A S col b T) (P : Plan T)

include r in
theorem flat (hi : i ∈ A) {x z : ℚ} (hx : x ∈ T.pure (col i)) (hz : z ∈ T.pure (col i))
    (h₁ : X.Active i x) (h₂ : X.Active i z) : T.rank (col i) x = T.rank (col i) z := by
  have hh (t u : ℚ) (ht : t ∈ T.pure (col i)) (hu : u ∈ T.pure (col i))
      (ha : X.Active i t) (hb : X.Active i u) (htu : t ≤ u) :
      T.rank (col i) t = T.rank (col i) u :=
    (T.runs _).flat _ ht _ hu htu fun z hz htz hzu =>
      (r.same _ hi _ hz ⟨ha.1.trans htz, hzu.trans_lt hb.2⟩).trans (r.same _ hi _ ht ha).symm
  exact (le_total x z).elim (hh x z hx hz h₁ h₂) (fun h => (hh z x hz hx h₂ h₁ h).symm)

def keep (X : Instance ι) (A : Finset ι) (col : ι → Fin s) (P : Plan T) :=
  A.filter fun i => ∃ t ∈ T.pure (col i), X.Active i t ∧ T.rank (col i) t ∉ P.cuts (col i)

include r in
theorem cost (hb : 0 ≤ B)
    (hw : ∀ i ∈ A, ∀ j ∈ A, Arc X y i j → 0 ≤ w i j)
    (he : ∀ i ∈ A, ∀ j ∈ A, Arc X y i j → bit S i = bit S j → w i j = 0)
    (hp : Double X y A w B) (c : Fin s) :
    Budget X y ((keep X A col P).filter fun i => col i = c) w (↑(2*len s:ℕ)*B) := by
  let K := (keep X A col P).filter fun i => col i = c
  have spec (i : ι) (hi : i ∈ K) : i ∈ A ∧ col i = c ∧
      ∃ t ∈ T.pure c, X.Active i t ∧ T.rank c t ∉ P.cuts c := by
    obtain ⟨hi,hc⟩ := mem_filter.mp hi
    rw [← hc]
    exact ⟨(mem_filter.mp hi).1,rfl,(mem_filter.mp hi).2⟩
  have sub : K ⊆ A := fun _ hi => (spec _ hi).1
  choose! time ht ha hk using fun i hi => (spec i hi).2.2
  let label := fun i => T.rank c (time i)
  have hl : Labelled X K T c label := by
    refine ⟨fun i hi => ⟨time i,ht i hi,ha i hi⟩,?_⟩
    intro i hi t ht' h
    have hc := (spec _ hi).2.1
    change T.rank c t = T.rank c (time i)
    rw [← hc]
    exact r.flat (sub hi) (hc.symm ▸ ht') (hc.symm ▸ ht i hi) h (ha i hi)
  have hs (i : ι) (hi : i ∈ K) : paint (label i) = bit S i := by
    apply ((T.runs c).correct _ (ht i hi)).trans
    have hc := (spec _ hi).2.1
    rw [← hc]
    exact r.same _ (sub hi) _ (hc.symm ▸ ht i hi) (ha _ hi)
  exact hl.cost P hk hb (fun i hi j hj => hw i (sub hi) j (sub hj))
    (fun i hi j hj h heq => he i (sub hi) j (sub hj) h <|
      (hs _ hi).symm.trans ((congrArg paint heq).trans (hs _ hj))) (hp.subset sub)

include r in
theorem cover (t : ℚ) (ht : t ∈ T.times) :
    ∃ F : Finset (Fin s), F.card ≤ charge s b ∧
      ∀ i ∈ active X (A \ keep X A col P) t, col i ∈ F := by
  have hw : T.schedule.words.card ≤ 2 ^ ((s.log2+1)*(b+1)) := by
    rw [pow_mul]
    exact r.words.trans (Nat.pow_le_pow_left (Nat.lt_log2_self) _)
  refine ⟨(univ.filter fun c => t ∉ T.pure c) ∪ P.selectedAt t,?_,?_⟩
  · apply (card_union_le _ _).trans
    apply (Nat.add_le_add (r.mixed _ ht) (P.load t ht hw)).trans
    unfold charge
    exact le_of_eq (by ring)
  · intro i hi
    obtain ⟨hi,ha⟩ := mem_filter.mp hi
    obtain ⟨hi,hk⟩ := mem_sdiff.mp hi
    by_cases h : t ∈ T.pure (col i)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by_contra fun hn =>
        hk (mem_filter.mpr ⟨hi,t,h,ha,hn⟩)⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)

end Row
end
end DSA.Batch.Change
