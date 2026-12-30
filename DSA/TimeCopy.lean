/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.TimeVirtual
public import DSA.ReserveIntervals
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# Earlier envelopes in a copy of the time scale

A virtual request from an earlier rank either covers or misses the copy.
We may therefore use the original label to test activity once the set of
earlier requests meeting the copy is fixed.
-/
namespace DSA.Time
open Finset Reserve.Variation
variable {ι : Type} {X : Instance ι} {α a : ℚ} {R U V : Node ι}
    {d e p : ℕ} {i : ι} {t : ℚ} {A : Type*} {m S : ℕ}

noncomputable def earlier (X : Instance ι) (α a : ℚ) (R : Node ι) (p e : ℕ)
    (V : Node ι) : Finset ι := by
  classical
  exact ((Ranked.family X α a R p).filter fun q =>
    q.depth < e ∧ ∃ t ∈ V.times, q.Active X t).image Ranked.label

theorem mem_earlier (hv : V ∈ level X α a R e) (ht : t ∈ V.times) :
    i ∈ earlier X α a R p e V ∧ X.Active i t ↔
      ∃ q ∈ Ranked.family X α a R p, q.depth < e ∧ q.label = i ∧ q.Active X t := by
  classical
  unfold earlier
  constructor
  · rintro ⟨hi,hact⟩
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
    obtain ⟨hq,he,u,hu,hu'⟩ := mem_filter.mp hq
    exact ⟨q,hq,he,rfl,((Ranked.mem_family.mp hq).agrees hv he hu hu' ht).mpr hact⟩
  · rintro ⟨q,hq,he,rfl,hact⟩
    exact ⟨mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,he,t,ht,hact⟩,rfl⟩,
      ((Ranked.mem_family.mp hq).original hact).2⟩

namespace Node
variable (hn : V.times.Nonempty)

def last (V : Node ι) := V.times.card - 1

noncomputable def time (hn : V.times.Nonempty) (j : ℕ) : ℚ :=
  V.times.orderEmbOfFin rfl ⟨min j V.last, lt_of_le_of_lt (min_le_right _ _)
    (Nat.sub_lt (card_pos.mpr hn) (by decide))⟩

theorem time_mem (j : ℕ) : time hn j ∈ V.times := orderEmbOfFin_mem _ _ _

theorem time_mono : Monotone (time hn) :=
  fun _ _ h => (V.times.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (min_le_min_right _ h))

theorem time_first : time hn 0 = V.times.min' hn := by
  simp only [time, Nat.zero_min]
  exact orderEmbOfFin_zero rfl (card_pos.mpr hn)

theorem time_last : time hn V.last = V.times.max' hn := by
  simp only [time, min_self]
  exact orderEmbOfFin_last rfl (card_pos.mpr hn)

theorem time_surj (ht : t ∈ V.times) : ∃ j ≤ V.last, time hn j = t := by
  have hm : t ∈ Set.range (V.times.orderEmbOfFin rfl) := by
    rw [range_orderEmbOfFin]
    exact ht
  obtain ⟨j,rfl⟩ := hm
  have hj : j.val ≤ V.last := Nat.le_pred_of_lt j.isLt
  refine ⟨j.val,hj,?_⟩
  simp only [time, min_eq_left hj]

end Node

/-- The number of marks so far is the integer coordinate of a unit. -/
def coord (M : Finset ℚ) (t : ℚ) : ℤ := (M.filter fun s => s ≤ t).card

theorem coord_mono (M : Finset ℚ) : Monotone (coord M) := by
  intro t u h
  exact Int.ofNat_le.mpr (card_le_card fun s hs =>
    mem_filter.mpr ⟨(mem_filter.mp hs).1,(mem_filter.mp hs).2.trans h⟩)

theorem InUnit.coord_eq {s : ℚ} {M : Finset ℚ} (h : InUnit M s t) :
    coord M s = coord M t := by
  unfold coord
  have he : M.filter (fun r => r ≤ s) = M.filter (fun r => r ≤ t) := by
    ext r
    simp only [mem_filter]
    exact ⟨fun ⟨hr,hl⟩ => ⟨hr,hl.trans h.2.1⟩,
      fun ⟨hr,hl⟩ => ⟨hr,le_of_not_gt fun h' => (h.2.2 r hr h').not_ge hl⟩⟩
  rw [he]

noncomputable def scaleCopy (root : ∀ i ∈ R.jobs, X.start i ∈ R.times) (ha : 0 < a)
    (hv : V ∈ level X α a R e) (hn : V.times.Nonempty) (p : ℕ)
    (hit : Fin m → A → ι → Bool) : Copy ι A m V.last where
  jobs := X
  earlier := earlier X α a R p e V
  time := Node.time hn
  monotone := Node.time_mono hn
  hit := hit
  endpoint := by
    intro i hi j _ ht
    obtain ⟨q,hq,he,rfl,hact⟩ :=
      (mem_earlier hv (Node.time_mem hn j)).mp ⟨hi,ht⟩
    rw [Node.time_first, Node.time_last]
    exact (Ranked.mem_family.mp hq).2.1.endpoint root ha hv he hn
      ⟨_,Node.time_mem hn j,ht⟩

theorem scaleCopy_occupied (root : ∀ i ∈ R.jobs, X.start i ∈ R.times) (ha : 0 < a)
    (hv : V ∈ level X α a R e) (hn : V.times.Nonempty) (p : ℕ)
    (hit : Fin m → A → ι → Bool) (g : Fin m) (x : A) (j : ℕ) :
    (scaleCopy root ha hv hn p hit).occupied g x j ↔
      ∃ q ∈ Ranked.family X α a R p, q.depth < e ∧ hit g x q.label ∧
        q.Active X (Node.time hn j) := by
  rw [Copy.occupied,decide_eq_true_iff]
  constructor
  · rintro ⟨i,hi,hx,ht⟩
    obtain ⟨q,hq,he,rfl,hact⟩ :=
      (mem_earlier hv (Node.time_mem hn j)).mp ⟨hi,ht⟩
    exact ⟨q,hq,he,hx,hact⟩
  · rintro ⟨q,hq,he,hx,ht⟩
    obtain ⟨hi,hact⟩ := (mem_earlier hv (Node.time_mem hn j)).mpr ⟨q,hq,he,rfl,ht⟩
    exact ⟨q.label,hi,hx,hact⟩

theorem scaleCopy_bound [Fintype A] (root : ∀ i ∈ R.jobs, X.start i ∈ R.times)
    (ha : 0 < a) (hv : V ∈ level X α a R e) (hn : V.times.Nonempty) (p : ℕ)
    (hit : Fin m → A → ι → Bool) {w : A → ℚ} (hw : ∀ x, 0 ≤ w x)
    (h₁ : ∑ x, w x ≤ 1) (hS : 8 ≤ S) (hm : m ≤ S) :
    let C := scaleCopy root ha hv hn p hit
    let P := C.partition w hw (coord (marks X α V) ∘ Node.time hn)
      ((coord_mono _).comp (Node.time_mono hn)) hS
    (∑ j ∈ range V.last, C.variation w j) ≤ (m : ℚ)*2 ∧
      ((range (V.last + 1)).image P.code).card ≤ S^200 := by
  intro C P
  exact ⟨C.total hw h₁,C.representatives hw h₁ _ ((coord_mono _).comp (Node.time_mono hn)) hS hm⟩

end DSA.Time
