/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepWeightedTreeTime

@[expose] public section

/-!
# Certificates for the machine's weighted recursion

A certificate retains the order of every cohort and the actual row
numbers chosen by the machine. Disjoint sibling gaps can be joined
without changing either part of the output.
-/
namespace DSA.Machine.Tiny.Forest

open DSA.Box DSA.Box.Auxiliary DSA.Box.Ordinary Finset
open DSA.Machine.Boxing.Outer (Answer combine)

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {τ : ℚ} {tag : ι ↪ ℕ}
    {D E F : ℚ → Prop} {A : Finset ι} {k l : ℕ} {f g : ι → ℕ}
    {xs ys zs rs : List ι} {gs : List (List ι)} {a b : Answer}

def answer (X : Instance ι) (tag : ι ↪ ℕ) (rs : List ι) (gs : List (List ι))
    (r : ι → ℕ) : Answer := (entries X tag rs r,gs.map (List.map (Boxing.item X tag)))

def Solved (X : Instance ι) (τ : ℚ) (tag : ι ↪ ℕ) (D : ℚ → Prop)
    (A : Finset ι) (k : ℕ) (f : ι → ℕ) (xs : List ι) (out : Answer) :=
  ∃ (rs : List ι) (gs : List (List ι)) (r : ι → ℕ) (n : ℚ → ℕ),
    out = answer X tag rs gs r ∧ rs.Nodup ∧ (∀ s ∈ gs,s.Sublist xs) ∧
    Family X τ xs.toFinset rs.toFinset (labels gs) ∧
    Fragment X τ D A k f (A ∪ rs.toFinset) r n

theorem Solved.empty (hb : ∀ i ∈ A, f i < k)
    (hc : ∀ j < k, ∀ t, D t → added X.height (here X A t) f j ≤ τ^18) :
    Solved X τ tag D A k f [] ([],[]) := by
  refine ⟨[],[],f,fun _ => k,rfl,by simp,by simp,?_,?_⟩
  · constructor <;> simp [labels,here,present,absent]
  · simpa using Fragment.empty hb hc

omit [DecidableEq ι] in
theorem entries_eq (h : ∀ i ∈ xs, f i = g i) : entries X tag xs f = entries X tag xs g :=
  List.map_congr_left (fun i hi => by rw [h _ hi])

theorem both {us : List ι} {ws : List (List ι)} {u v r : ι → ℕ} {n : ℚ → ℕ}
    (hu : rs.Nodup) (hv : us.Nodup)
    (hh : ∀ s ∈ gs,s.Sublist ys) (hw : ∀ s ∈ ws,s.Sublist zs)
    (h₁ : Family X τ ys.toFinset rs.toFinset (labels gs))
    (h₂ : Family X τ zs.toFinset us.toFinset (labels ws))
    (hy : ys.Sublist xs) (hz : zs.Sublist xs) (hd : Disjoint ys.toFinset zs.toFinset)
    (he : ys.toFinset ∪ zs.toFinset = xs.toFinset)
    (hr : ∀ i ∈ rs.toFinset, r i = u i) (hs : ∀ i ∈ us.toFinset, r i = v i)
    (h : Fragment X τ D A k f (A ∪ rs.toFinset ∪ us.toFinset) r n) :
    Solved X τ tag D A k f xs
      (combine (answer X tag rs gs u) (answer X tag us ws v)) := by
  refine ⟨rs ++ us,gs ++ ws,r,n,?_,?_,?_,?_,?_⟩
  · have hru : entries X tag rs r = entries X tag rs u :=
      entries_eq fun i hi => hr i (List.mem_toFinset.mpr hi)
    have hrv : entries X tag us r = entries X tag us v :=
      entries_eq fun i hi => hs i (List.mem_toFinset.mpr hi)
    simp only [answer,Boxing.Outer.combine,entries,List.map_append] at *
    rw [hru,hrv]
  · refine List.nodup_append.mpr ⟨hu,hv,?_⟩
    exact fun i hi j hj heq => disjoint_left.mp (hd.mono h₁.subset h₂.subset)
      (List.mem_toFinset.mpr hi) (List.mem_toFinset.mpr (heq.symm ▸ hj))
  · intro s hs
    exact (List.mem_append.mp hs).elim (fun hl => (hh _ hl).trans hy) (fun hl => (hw _ hl).trans hz)
  · rw [← he,List.toFinset_append,labels_append]
    exact h₁.join h₂ hd
  · rw [List.toFinset_append,← union_assoc]
    exact h

theorem Solved.join (ha : Solved X τ tag E A k f ys a) (hb : Solved X τ tag F A k f zs b)
    (hy : ys.Sublist xs) (hz : zs.Sublist xs) (hd : Disjoint ys.toFinset zs.toFinset)
    (he : ys.toFinset ∪ zs.toFinset = xs.toFinset) (hf : ∀ i ∈ A, f i < k)
    (cover : ∀ t, D t ↔ E t ∨ F t) (dis : ∀ t, E t → ¬ F t) :
    Solved X τ tag D A k f xs (combine a b) := by
  obtain ⟨rs,gs,u,n,rfl,hu,hh,h₁,hE⟩ := ha
  obtain ⟨us,ws,v,m,rfl,hv,hw,h₂,hF⟩ := hb
  obtain ⟨r,q,hr,hs,h⟩ := join_rows hE hF hf cover dis
  rw [← union_assoc,union_right_comm A,union_self] at h
  exact both hu hv hh hw h₁ h₂ hy hz hd he
    (fun _ hi => hr _ (mem_union_right _ hi)) (fun _ hi => hs _ (mem_union_right _ hi)) h

theorem Solved.widen (ha : Solved X τ tag E A k f xs a) (hv : Valid X D A τ k f)
    (he : ∀ t, E t → D t) : Solved X τ tag D A k f xs a := by
  have hb : Solved X τ tag (fun t => D t ∧ ¬ E t) A k f [] ([],[]) :=
    Solved.empty hv.bound (fun j hj t ht => hv.capacity j hj t ht.1)
  have hc := ha.join hb (List.Sublist.refl _) (List.nil_sublist _) (by simp) (by simp)
    hv.bound (D := D) (by intro t; specialize he t; tauto) (fun _ h h' => h'.2 h)
  simpa [Boxing.Outer.combine] using hc

theorem Solved.prepend {M : Finset ℚ}
    (hb : Solved X τ tag D (A ∪ rs.toFinset) l g zs b)
    (hu : rs.Nodup) (hh : ∀ s ∈ gs,s.Sublist ys)
    (h₁ : Family X τ ys.toFinset rs.toFinset (labels gs))
    (hy : ys.Sublist xs) (hz : zs.Sublist xs) (hd : Disjoint ys.toFinset zs.toFinset)
    (he : ys.toFinset ∪ zs.toFinset = xs.toFinset)
    (ht : 0 < τ) (hin : ∀ i ∈ xs,∀ t,X.Active i t → D t)
    (hp : Applied X D A rs.toFinset τ k f M l g) :
    Solved X τ tag D A k f xs (combine (answer X tag rs gs g) b) := by
  obtain ⟨us,ws,v,m,rfl,hv,hw,h₂,h⟩ := hb
  refine both hu hv hh hw h₁ h₂ hy hz hd he
    (fun _ hi => h.agrees _ (mem_union_right _ hi)) (fun _ _ => rfl)
    (h.prepend ht subset_union_left hp.old ?_ hp.grows hp.price)
  intro i hi hne
  exact hin i (hy.subset (List.mem_toFinset.mp (h₁.subset ((mem_union.mp hi).resolve_left hne))))

end DSA.Machine.Tiny.Forest
