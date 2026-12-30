/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Basic

@[expose] public section

/-!
# Signing intervals with discrepancy at most one

Each event occurs in two matchings. The first pairs consecutive positions
in the ordered list, and the second pairs the two events of each request.
We eliminate the first two positions recursively. If their labels differ,
merge those labels for the recursive call. Their two surviving occurrences
then have opposite signs, so the first two positions can be restored.
-/

namespace DSA.Sweep.Signs

variable {α ι : Type} [DecidableEq ι]

def mass (l : List α) (f : α → ι) (s : α → ℤ) (i : ι) : ℤ :=
  (l.map fun a => if f a = i then s a else 0).sum

@[simp] theorem mass_nil (f : α → ι) (s : α → ℤ) (i : ι) :
    mass [] f s i = 0 := rfl

theorem mass_cons (a : α) (l : List α) (f : α → ι) (s : α → ℤ) (i : ι) :
    mass (a :: l) f s i = (if f a = i then s a else 0) + mass l f s i := by
  simp [mass]

def Unit (z : ℤ) : Prop := z = 1 ∨ z = -1

def Good (l : List α) (s : α → ℤ) : Prop :=
  (∀ a ∈ l, Unit (s a)) ∧ ∀ p q, l = p ++ q → |(p.map s).sum| ≤ 1

def Twice (l : List α) (f : α → ι) : Prop :=
  ∀ i, mass l f (fun _ => 1) i = 0 ∨ mass l f (fun _ => 1) i = 2

def Solution (l : List α) (f : α → ι) : Prop :=
  ∃ s, Good l s ∧ ∀ i, mass l f s i = 0

variable {l : List α} {f : α → ι} {s : α → ℤ} {i j : ι}

theorem mass_nonneg (l : List α) (f : α → ι) (i : ι) :
    0 ≤ mass l f (fun _ => 1) i := by
  induction l with
  | nil => simp
  | cons a l ih => rw [mass_cons]; split <;> omega

theorem mass_zero (h : mass l f (fun _ => 1) i = 0) (s : α → ℤ) :
    mass l f s i = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [mass_cons] at h ⊢
    have := mass_nonneg l f i
    split <;> rename_i ha <;> simp [ha] at h ⊢
    · omega
    · exact ih h

theorem mass_one (h : mass l f (fun _ => 1) i = 1) (hs : ∀ a ∈ l, Unit (s a)) :
    Unit (mass l f s i) := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [mass_cons] at h ⊢
    by_cases ha : f a = i
    · simp [ha] at h ⊢
      rw [mass_zero (by omega : mass l f (fun _ => 1) i = 0) s, add_zero]
      exact hs _ (by simp)
    · simp [ha] at h ⊢
      exact ih h (fun b hb => hs b (List.mem_cons_of_mem _ hb))

def join (f : α → ι) (i j : ι) : α → ι := fun a => if f a = j then i else f a

theorem mass_join (l : List α) (s : α → ℤ) (f : α → ι) (hij : i ≠ j) (k : ι) :
    mass l (join f i j) s k =
      if k = i then mass l f s i + mass l f s j else if k = j then 0 else mass l f s k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [mass_cons, ih]
    by_cases ha : f a = j
    · by_cases hk : k = i
      · simp [mass_cons, join, ha, hk, hij.symm]; omega
      · by_cases h : k = j
        · simp [join, ha, h, hij, hij.symm]
        · simp [mass_cons, join, ha, hk, h, Ne.symm h, Ne.symm hk]
    · by_cases hk : k = i
      · simp [mass_cons, join, ha, hk]; omega
      · by_cases h : k = j
        · simp [join, ha, h, hij.symm]
        · simp [mass_cons, join, ha, hk, h]

variable [DecidableEq α]

private theorem restore {u v : α} (hn : (u :: v :: l).Nodup) (hs : Good l s)
    {z : ℤ} (hz : Unit z)
    (fix : ∀ i, (if f u = i then z else 0) + (if f v = i then -z else 0) +
      mass l f s i = 0) : Solution (u :: v :: l) f := by
  obtain ⟨hu, hv⟩ := List.nodup_cons.mp hn
  have huv : u ≠ v := fun e => hu (List.mem_cons.mpr (Or.inl e))
  have hul : u ∉ l := fun h => hu (List.mem_cons_of_mem _ h)
  have hvl := (List.nodup_cons.mp hv).1
  let t := fun a => if a = u then z else if a = v then -z else s a
  have tu : t u = z := by simp [t]
  have tv : t v = -z := by simp [t, huv.symm]
  have tl (a : α) (ha : a ∈ l) : t a = s a := by
    have hu' : a ≠ u := fun h => hul (h ▸ ha)
    have hv' : a ≠ v := fun h => hvl (h ▸ ha)
    simp [t, hu', hv']
  refine ⟨t, ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact tu.symm ▸ hz
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [tv]
      unfold Unit at *
      omega
    · rw [tl a ha]
      exact hs.1 a ha
  · intro p q he
    cases p with
    | nil => simp
    | cons a p =>
      obtain ⟨rfl, he1⟩ := List.cons.inj he
      cases p with
      | nil =>
        rw [List.map_cons, tu]
        rcases hz with h | h <;> simp [h]
      | cons b p =>
        obtain ⟨rfl, he2⟩ := List.cons.inj he1
        have hp : p.map t = p.map s :=
          List.map_congr_left fun a ha => tl a (by rw [he2]; exact List.mem_append_left _ ha)
        simpa [tu, tv, hp] using hs.2 p q he2
  · intro i
    have eq : mass l f t i = mass l f s i := by
      unfold mass
      exact congrArg List.sum (List.map_congr_left fun a ha => by rw [tl _ ha])
    rw [mass_cons, mass_cons, tu, tv, eq, ← add_assoc]
    exact fix i

theorem solve (hn : l.Nodup) (h : Twice l f) : Solution l f := by
  induction l using List.twoStepInduction generalizing f with
  | nil =>
    refine ⟨fun _ => 1, ⟨by simp, ?_⟩, by simp⟩
    intro p q he
    have hp : p = [] := by simpa using (List.append_eq_nil_iff.mp he.symm).1
    simp [hp]
  | singleton a =>
    have := h (f a)
    simp [mass_cons] at this
  | cons_cons u v l ih =>
    have hn' := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).2
    have other (i : ι) (hu : f u ≠ i) (hv : f v ≠ i) :
        mass l f (fun _ => 1) i = 0 ∨ mass l f (fun _ => 1) i = 2 := by
      simpa [mass_cons, hu, hv] using h i
    by_cases he : f u = f v
    · have h' : Twice l f := by
        intro i
        by_cases hi : f v = i
        · have hh := h i
          have hp := mass_nonneg l f i
          simp [mass_cons, he, hi] at hh
          omega
        · exact other i (by rwa [he]) hi
      obtain ⟨s, hs, hc⟩ := ih hn' h'
      refine restore hn hs (z := 1) (Or.inl rfl) ?_
      intro i
      rw [he, hc]
      split <;> omega
    · have hu : mass l f (fun _ => 1) (f u) = 1 := by
        have hh := h (f u)
        have hp := mass_nonneg l f (f u)
        simp [mass_cons, Ne.symm he] at hh
        omega
      have hv : mass l f (fun _ => 1) (f v) = 1 := by
        have hh := h (f v)
        have hp := mass_nonneg l f (f v)
        simp [mass_cons, he] at hh
        omega
      have h' : Twice l (join f (f u) (f v)) := by
        intro i
        simp only [mass_join _ _ _ he, hu, hv]
        split
        · right; rfl
        · rename_i hni
          split
          · left; rfl
          · rename_i hnj
            exact other i (Ne.symm hni) (Ne.symm hnj)
      obtain ⟨s, hs, hc⟩ := ih hn' h'
      have hsum : mass l f s (f u) + mass l f s (f v) = 0 := by
        simpa [mass_join _ _ _ he] using hc (f u)
      refine restore hn hs (mass_one hv hs.1) ?_
      intro i
      by_cases hi : f u = i
      · subst i
        simpa [Ne.symm he, add_comm] using hsum
      by_cases hj : f v = i
      · subst i
        simp [he]
      simpa [hi, hj, Ne.symm hi, Ne.symm hj, mass_join _ _ _ he] using hc i

end DSA.Sweep.Signs

namespace DSA.Sweep.Signs

variable {ι : Type} [DecidableEq ι] (X : Instance ι) (I : Finset ι)

/-- Equal times are processed all together when computing a slot sum. -/
def time (e : ι × Bool) : ℚ := if e.2 then X.start e.1 else X.stop e.1

noncomputable def events : List (ι × Bool) :=
  I.toList.map (fun i => (i, true)) ++ I.toList.map (fun i => (i, false))

noncomputable def ordered : List (ι × Bool) :=
  (events I).mergeSort fun e f => decide (time X e ≤ time X f)

omit [DecidableEq ι] in
theorem events_nodup : (events I).Nodup := by
  refine List.nodup_append.mpr ⟨List.Nodup.map ?_ I.nodup_toList,
    List.Nodup.map ?_ I.nodup_toList, ?_⟩
  · exact fun _ _ he => (Prod.mk.inj he).1
  · exact fun _ _ he => (Prod.mk.inj he).1
  · intro p hp q hq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
    simp

omit [DecidableEq ι] in
theorem ordered_perm : (ordered X I).Perm (events I) := List.mergeSort_perm _ _

omit [DecidableEq ι] in
theorem ordered_mono :
    (ordered X I).Pairwise fun e f => time X e ≤ time X f := by
  let le := fun e f => decide (time X e ≤ time X f)
  have ht : ∀ i j k, le i j = true → le j k = true → le i k = true := by
    simp only [le, decide_eq_true_eq]
    exact fun _ _ _ a b => a.trans b
  have hc : ∀ i j, (le i j || le j i) = true := by
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    exact fun i j => le_total _ _
  exact (List.pairwise_mergeSort ht hc (events I)).imp fun e => of_decide_eq_true e

theorem sum_events (w : ι × Bool → ℤ) :
    ((ordered X I).map w).sum = ∑ i ∈ I, (w (i, true) + w (i, false)) := by
  rw [((ordered_perm X I).map w).sum_eq, events, List.map_append, List.sum_append,
    List.map_map, List.map_map, ← List.sum_toFinset _ I.nodup_toList,
    ← List.sum_toFinset _ I.nodup_toList, Finset.toList_toFinset, Finset.sum_add_distrib]
  rfl

theorem event_mass (s : ι × Bool → ℤ) (i : ι) :
    mass (ordered X I) Prod.fst s i = if i ∈ I then s (i, true) + s (i, false) else 0 := by
  rw [mass, sum_events]
  simp [← ite_add_zero]

omit [DecidableEq ι] in
private theorem filter_initial (t : ℚ) (l : List (ι × Bool))
    (h : l.Pairwise fun e f => time X e ≤ time X f) :
    ∃ q, l = l.filter (fun e => decide (time X e ≤ t)) ++ q := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp h
    by_cases he : time X a ≤ t
    · obtain ⟨q, hq⟩ := ih hl
      exact ⟨q, by simpa [he] using hq⟩
    · have hnil : l.filter (fun e => decide (time X e ≤ t)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        exact fun e hmem he' => he ((ha _ hmem).trans (of_decide_eq_true he'))
      exact ⟨a :: l, by simp [he, hnil]⟩

omit [DecidableEq ι] in
private theorem filtered_sum (s : ι × Bool → ℤ) (t : ℚ) (l : List (ι × Bool)) :
    ((l.filter (fun e => decide (time X e ≤ t))).map s).sum =
      (l.map fun e => if time X e ≤ t then s e else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : time X a ≤ t <;> simp [h, ih]

/-- The signs are fixed for the whole interval. Prefixes include all
events at the specified time, hence an ending interval contributes zero
and an arriving interval already contributes its sign. -/
theorem interval_signs :
    ∃ σ : ι → ℤ, (∀ i ∈ I, σ i = 1 ∨ σ i = -1) ∧
      ∀ t, |∑ i ∈ I, (if X.Active i t then σ i else 0)| ≤ 1 := by
  have hn := (ordered_perm X I).nodup_iff.mpr (events_nodup I)
  have he : Twice (ordered X I) Prod.fst := by
    intro i
    rw [event_mass]
    split <;> simp
  obtain ⟨s, hs, hc⟩ := solve hn he
  refine ⟨fun i => s (i, true), ?_, fun t => ?_⟩
  · intro i hi
    apply hs.1
    rw [(ordered_perm X I).mem_iff]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩)
  · obtain ⟨q, hq⟩ := filter_initial X t _ (ordered_mono X I)
    have hb := hs.2 _ _ hq
    rw [filtered_sum, sum_events] at hb
    convert hb using 2
    apply Finset.sum_congr rfl
    intro i hi
    have hc' := hc i
    rw [event_mass, ite_eq_left hi] at hc'
    by_cases h : X.start i ≤ t
    · by_cases h' : X.stop i ≤ t
      · simp [time, h, h', Instance.Active, not_lt.mpr h', hc']
      · simp [time, h, h', Instance.Active, lt_of_not_ge h']
    · have h' : ¬ X.stop i ≤ t := fun ht => h ((X.valid i).le.trans ht)
      simp [time, h, h', Instance.Active]

end DSA.Sweep.Signs
