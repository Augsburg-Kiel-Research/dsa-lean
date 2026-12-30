/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMProgram

@[expose] public section
namespace DSA.RAM.UnitHeap
open Box Box.Fast
variable {n a b s k i j d W : ℕ} {xs ys zs : List ℕ} {gs ps : List (List ℕ)} {X : Instance ℕ}

variable {α : Type}

theorem split_sorted {us : List α} {p : α → Bool}
    (h : us.Pairwise (fun i j => p j = true → p i = true)) :
    us.filter p ++ us.filter (fun i => !p i) = us := by
  induction us with
  | nil => simp
  | cons i us ih =>
    rw [List.pairwise_cons] at h
    by_cases hi : p i = true
    · simp [hi,ih h.2]
    · have h₀ : us.filter p = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        exact fun j hj => hi (h.1 j (List.mem_filter.mp hj).1 (List.mem_filter.mp hj).2)
      have hh := ih h.2
      rw [h₀,List.nil_append] at hh
      simp [hi,h₀,hh]

theorem sorted_append {us vs : List α} (A : Stable α)
    (hd : (us++vs).Nodup) (h : ∀ i ∈ us, ∀ j ∈ vs, ¬ A.rel j i = true) :
    A.order.sort (us++vs) = A.order.sort us ++ A.order.sort vs := by
  classical
  let p := fun i => decide (i ∈ us)
  have he : (us++vs).filter p = us := by
    have hu : us.filter p = us := List.filter_eq_self.mpr fun i hi => decide_eq_true hi
    have hv : vs.filter p = [] := List.eq_nil_iff_forall_not_mem.mpr fun j hj =>
      (List.nodup_append.mp hd).2.2 j (of_decide_eq_true (List.mem_filter.mp hj).2)
        j (List.mem_filter.mp hj).1 rfl
    rw [List.filter_append,hu,hv,List.append_nil]
  have hf : (us++vs).filter (fun i => !p i) = vs := by
    have hu : us.filter (fun i => !p i) = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun j hj => by simp [p] at hj
    have hv : vs.filter (fun i => !p i) = vs :=
      List.filter_eq_self.mpr fun j hj => by
        simp [p,show j ∉ us from fun hj' => (List.nodup_append.mp hd).2.2 j hj' j hj rfl]
    rw [List.filter_append,hu,hv,List.nil_append]
  have hp := A.order.perm (us++vs)
  have ho : (A.order.sort (us++vs)).Pairwise (fun i j => p j = true → p i = true) := by
    refine List.pairwise_of_forall_sublist ?_
    intro i j hij hj
    rcases List.mem_append.mp (hp.mem_iff.mp (earlier.left hij)) with hi | hi
    · exact decide_eq_true hi
    · exact False.elim (h j (of_decide_eq_true hj) i hi ((A.sorted _).forall_sublist hij))
  have hs := split_sorted ho
  rw [← A.filter hd,← A.filter hd,he,hf] at hs
  exact hs.symm

def stripOrder (X : Instance ℕ) (d : ℕ) :=
  if d%2 = 0 then endOrder X else startOrder X

def byStrip (X : Instance ℕ) : Stable (ℕ × ℕ) where
  rel p q := decide (p.2 < q.2) || (decide (p.2 = q.2) && (stripOrder X p.2).rel p.1 q.1)
  trans := by
    intro p q r hp hq
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at *
    rcases hp with hp|⟨he,hp⟩ <;> rcases hq with hq|⟨hf,hq⟩
    · exact .inl (hp.trans hq)
    · exact .inl (hp.trans_eq hf)
    · exact .inl (he.trans_lt hq)
    · rw [← he] at hq
      exact .inr ⟨he.trans hf,(stripOrder X _).trans _ _ _ hp hq⟩
  total := by
    intro p q
    rcases lt_trichotomy p.2 q.2 with hh|hh|hh
    · simp [hh]
    · simpa [hh] using (stripOrder X q.2).total p.1 q.1
    · simp [hh]

theorem strip_label (X : Instance ℕ) (d : ℕ) (xs : List ℕ) :
    ((byStrip X).order.sort (Strips.label d xs)).map Prod.fst =
      (stripOrder X d).order.sort xs := by
  have hh : (Strips.label d xs).map Prod.fst = xs := by simp [Strips.label,Function.comp_def]
  have hv := List.map_mergeSort (r:=(byStrip X).rel) (s:=(stripOrder X d).rel)
    (f:=Prod.fst) (l:=Strips.label d xs) (by
      intro i hi j hj
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hj
      simp [byStrip])
  rw [hh] at hv
  exact hv

theorem strip_order (X : Instance ℕ) (b s n d : ℕ) (p : ℕ → Bool)
    (xs ys : List ℕ) (hd : (Strips.trace (b*s) n d p xs ys).Nodup) :
    ((byStrip X).order.sort (Strips.trace (b*s) n d p xs ys)).map Prod.fst =
      (alternate b s n (stripOrder X (d+1)) (stripOrder X d) p xs ys).boxes.flatten := by
  induction n generalizing d p xs ys with
  | zero => simp [Strips.trace,alternate,Stable.order]
  | succ n ih =>
    rw [Strips.trace] at hd ⊢
    rw [alternate]
    dsimp only
    rw [sorted_append (byStrip X) hd (by
      intro i hi j hj
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
      have hh := (Strips.trace_range _ _ _ _ _ _ _ hj).1
      simp [byStrip,show ¬j.2 < d by omega,show j.2 ≠ d by omega]),
      List.map_append,strip_label,ih _ _ _ _ (List.nodup_append.mp hd).2.1,List.flatten_append]
    have hlen : ((stripOrder X d).order.sort (fetch p (b*s) xs).chosen).length ≤ b*s := by
      rw [((stripOrder X d).order.perm _).length_eq,(fetch_spec p (b*s) xs).1,List.length_take]
      omega
    rw [Box.batches_flatten hlen,show stripOrder X (d+1+1) = stripOrder X d by
      unfold stripOrder
      rw [show (d+1+1)%2 = d%2 by omega]]

end DSA.RAM.UnitHeap
