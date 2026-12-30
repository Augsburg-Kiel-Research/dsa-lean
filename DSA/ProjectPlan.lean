/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectGrid

@[expose] public section

namespace DSA.Project
open Finset
open scoped Classical
noncomputable section

/-! A plan is an intermediate certificate, used only in the comparison
argument. Private reservations take one whole request. A shared room
takes whole medium requests and arbitrary fractions of tiny ones.
Every gain is attached to the full lifetime of its request. -/

variable {ι : Type} [Fintype ι] {X : Instance ι} {p : Params}

structure Entry (ι : Type) where
  seg : Seg
  gain : ι → ℚ
  shared : Prop

namespace Entry

def Busy (X : Instance ι) (e : Entry ι) (t : ℚ) :=
  ∃ i, X.Active i t ∧ 0 < e.gain i

def Clear (X : Instance ι) (e f : Entry ι) :=
  ∀ t, e.Busy X t → f.Busy X t → Apart e.seg f.seg

variable {e f : Entry ι}

omit [Fintype ι] in
theorem Clear.symm (h : e.Clear X f) : f.Clear X e :=
  fun t hf he => (h t he hf).symm

structure Good (X : Instance ι) (p : Params) (z : ι → ℚ) (e : Entry ι) : Prop where
  valid : Proper e.seg
  used : ∃ i, 0 < e.gain i
  nonneg : ∀ i, 0 ≤ e.gain i
  whole : ∀ i, p.h < X.height i → 0 < e.gain i → e.gain i = X.height i
  anchor : ∀ i, p.η < X.height i → 0 < e.gain i → e.seg.1 = z i
  single : ¬e.shared → ∃ j, p.h < X.height j ∧ X.height j ≤ width e.seg ∧
    ∀ i, 0 < e.gain i → i = j
  room : e.shared → ∃ w V : ℚ, p.b / p.N ≤ w ∧ 0 ≤ V ∧
    (1+p.b)*(V+p.b*w) ≤ width e.seg ∧
    (∀ i, p.h < X.height i → 0 < e.gain i → X.height i ≤ p.η*w) ∧
    (∀ i, 0 < e.gain i → X.height i ≤ p.η) ∧
    ∀ t, (∑ i ∈ X.live t, e.gain i) ≤ V

theorem Good.not_clear {z : ι → ℚ} (h : e.Good X p z) : ¬ e.Clear X e := by
  obtain ⟨i,hi⟩ := h.used
  have hh : e.Busy X (X.start i) := ⟨i,X.active_start i,hi⟩
  exact fun g => (g _ hh hh).no ⟨h.valid,h.valid⟩

end Entry

def served (E : Finset (Entry ι)) (i : ι) := ∑ e ∈ E, e.gain i

def mass (X : Instance ι) (a : ι → ℚ) (t : ℚ) := ∑ i ∈ X.live t, a i

def rooms (E : Finset (Entry ι)) := E.filter Entry.shared

structure Plan (X : Instance ι) (p : Params) (z : ι → ℚ) (R : Seg)
    (a : ι → ℚ) (n : ℕ) (u : ℚ) (E : Finset (Entry ι)) : Prop where
  good : ∀ e ∈ E, e.Good X p z
  site : ∀ e ∈ E, Contains R e.seg
  sep : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → e.Clear X f
  count : (rooms E).card ≤ n
  sub : ∀ i, served E i ≤ a i
  loss : ∀ t, mass X a t ≤ u + mass X (served E) t

variable {E F : Finset (Entry ι)} {z a b : ι → ℚ} {R S : Seg} {n m : ℕ} {u v : ℚ}

theorem mass_add (X : Instance ι) (a b : ι → ℚ) (t : ℚ) :
    mass X (fun i => a i + b i) t = mass X a t + mass X b t := sum_add_distrib

theorem mass_sum {α : Type} (X : Instance ι) (T : Finset α) (a : α → ι → ℚ) (t : ℚ) :
    mass X (fun i => ∑ j ∈ T, a j i) t = ∑ j ∈ T, mass X (a j) t := sum_comm

namespace Plan

theorem none (ha : ∀ i, 0 ≤ a i) (hl : ∀ t, mass X a t ≤ u) :
    Plan X p z R a n u ∅ := by
  constructor <;> simp [served,rooms,mass,ha] 
  exact hl

theorem one {e : Entry ι} (h : e.Good X p z) (hs : Contains R e.seg)
    (hn : e.shared → 1 ≤ n) : Plan X p z R e.gain n 0 {e} := by
  refine ⟨by simpa,by simpa,by simp,?_,by simp [served],?_⟩
  · by_cases hh : e.shared
    · simpa [rooms,filter_singleton,hh] using hn hh
    simp [rooms,filter_singleton,hh]
  simp [served,mass]

theorem gain_le (h : Plan X p z R a n u E) {e} (he : e ∈ E) (i : ι) :
    e.gain i ≤ served E i :=
  single_le_sum (f := fun e => e.gain i) (fun _ hf => (h.good _ hf).nonneg i) he

theorem gain_sub (h : Plan X p z R a n u E) {e} (he : e ∈ E) (i : ι) :
    e.gain i ≤ a i := (h.gain_le he i).trans (h.sub i)

theorem nonneg (h : Plan X p z R a n u E) (i : ι) : 0 ≤ served E i :=
  sum_nonneg fun _ he => (h.good _ he).nonneg i

theorem mono (h : Plan X p z R a n u E) (hr : Contains S R)
    (hn : n ≤ m) (hu : u ≤ v) : Plan X p z S a m v E :=
  ⟨h.good,fun _ he => hr.trans (h.site _ he),h.sep,h.count.trans hn,h.sub,
    fun t => (h.loss t).trans (add_le_add_left hu _)⟩

theorem weaken (h : Plan X p z R a n u E) (hr : Contains S R)
    (hn : n ≤ m) (hab : ∀ i, a i ≤ b i)
    (hl : ∀ t, u + mass X b t ≤ v + mass X a t) : Plan X p z S b m v E := by
  refine ⟨h.good,fun _ he => hr.trans (h.site _ he),h.sep,h.count.trans hn,
    fun i => (h.sub i).trans (hab i),?_⟩
  intro t
  linarith [hl t,h.loss t]

theorem join (h : Plan X p z R a n u E) (g : Plan X p z R b m v F)
    (hs : ∀ e ∈ E, ∀ f ∈ F, e.Clear X f) :
    Plan X p z R (fun i => a i + b i) (n+m) (u+v) (E ∪ F) := by
  have hd : Disjoint E F :=
    disjoint_left.mpr fun _ he hf => (h.good _ he).not_clear (hs _ he _ hf)
  have heq : served (E ∪ F) = fun i => served E i + served F i :=
    funext fun _ => sum_union hd
  refine ⟨fun _ he => (mem_union.mp he).elim (h.good _) (g.good _),
    fun _ he => (mem_union.mp he).elim (h.site _) (g.site _),?_,?_,?_,?_⟩
  · intro e he f hf hn
    rcases mem_union.mp he with he|he <;> rcases mem_union.mp hf with hf|hf
    · exact h.sep e he f hf hn
    · exact hs e he f hf
    · exact (hs f hf e he).symm
    exact g.sep e he f hf hn
  · rw [rooms,filter_union]
    exact (card_union_le ..).trans (Nat.add_le_add h.count g.count)
  · rw [heq]
    exact fun i => add_le_add (h.sub i) (g.sub i)
  intro t
  rw [heq,mass_add,mass_add]
  linarith [h.loss t,g.loss t]

end Plan

theorem Plan.joinAll {α : Type} {T : Finset α}
    {E : α → Finset (Entry ι)} {b : α → ι → ℚ} {m : α → ℕ} {v : α → ℚ}
    (h : ∀ i ∈ T, Plan X p z R (b i) (m i) (v i) (E i))
    (hs : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ e ∈ E i, ∀ f ∈ E j, e.Clear X f) :
    Plan X p z R (fun x => ∑ i ∈ T, b i x) (∑ i ∈ T, m i)
      (∑ i ∈ T, v i) (T.biUnion E) := by
  have hd : (T : Set α).PairwiseDisjoint E := by
    intro i hi j hj hn
    exact disjoint_left.mpr fun e he hf =>
      ((h i hi).good e he).not_clear (hs i hi j hj hn e he e hf)
  have heq : served (T.biUnion E) = fun x => ∑ i ∈ T, served (E i) x :=
    funext fun _ => sum_biUnion hd
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
    exact (h i hi).good _ he
  · intro e he
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
    exact (h i hi).site _ he
  · intro e he f hf hn
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
    obtain ⟨j,hj,hf⟩ := mem_biUnion.mp hf
    by_cases hij : i = j
    · subst j
      exact (h i hi).sep e he f hf hn
    exact hs i hi j hj hij e he f hf
  · have hh : rooms (T.biUnion E) ⊆ T.biUnion (fun i => rooms (E i)) := by
      intro e he
      obtain ⟨he,hg⟩ := mem_filter.mp he
      obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨he,hg⟩⟩
    exact (card_le_card hh).trans (card_biUnion_le.trans
      (sum_le_sum fun i hi => (h i hi).count))
  · rw [heq]
    exact fun x => sum_le_sum fun i hi => (h i hi).sub x
  intro t
  rw [heq,mass_sum,mass_sum,← sum_add_distrib]
  exact sum_le_sum fun i hi => (h i hi).loss t

end
end DSA.Project
