/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallOuter

@[expose] public section

/-!
# Alternating the two ledgers

The previous bank's varying intervals have both endpoints marked. Hence in
each child, the old second ledger has constant occupancy throughout the
support. We use that ledger first in the child.
-/
namespace DSA.Box.Fine
open Finset
open Algorithm (markers markers_eq support restrict_changes)

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {b s : ℕ}
    {P Q : Ledger ι} {xs ys : List ι}

structure Node (X : Instance ι) (b s : ℕ) (P Q : Ledger ι) (xs : List ι) : Prop where
  nodup : xs.Nodup
  left : Valid X b (cap b s) P
  right : Valid X b (cap b s) Q
  apart : (jobs P).Disjoint (jobs Q)
  fresh : ∀ i ∈ xs, i ∉ (jobs (P++Q)).toFinset
  uniform : ∀ t u, support X xs t → support X xs u → live X t P = live X u P
  changes : (changing X (jobs (P++Q)).toFinset (support X xs)).card ≤ 2*budget (b*s*s)

theorem Node.ready (h : Node X b s P Q xs) :
    Valid X b (cap b s + cap b s) (P++Q) :=
  h.left.join h.right h.apart

abbrev Fork (ι : Type) := Output ι × List ℚ × List ι

def turn (X : Instance ι) (b s : ℕ) (P Q : Ledger ι) (j : ι) (ys : List ι) : Fork ι :=
  let xs := j::ys
  let ms := markers X (jobs (P++Q)).toFinset xs (X.start j)
  let yes := xs.filter (hits X ms)
  let rest := xs.filter fun i => !hits X ms i
  let g := balanced X b s (levels (b*s*s)) ms yes
  let r := layers X b s (levels (b*s*s)) ms yes (vacant b (live X (X.start j) P))
  ((r,g.ordinary),ms,rest)

structure Branch (X : Instance ι) (b s : ℕ) (P Q : Ledger ι) (xs : List ι)
    (w : Fork ι) : Prop where
  part : ∃ yes, Correct X b s yes (data w.1) ∧ (yes ++ w.2.2).Perm xs
  smaller : w.2.2.length < xs.length
  ready : Valid X b (cap b s + cap b s) (Q++(P++w.1.1))
  keys : ∀ i ∈ w.2.2, ∀ t, X.Active i t → key w.2.1 t = key w.2.1 (X.start i)
  child : ∀ (k : List ℚ) (ys : List ι), ys.Sublist w.2.2 →
    (∀ i ∈ ys, key w.2.1 (X.start i) = k) → Node X b s Q (P++w.1.1) ys

theorem turn_spec (hb : 0 < b) (hs : 0 < s) {j : ι} (h : Node X b s P Q (j::ys)) :
    Branch X b s P Q (j::ys) (turn X b s P Q j ys) := by
  let xs := j::ys
  let D := support X xs
  let A := (jobs (P++Q)).toFinset
  let ms := markers X A xs (X.start j)
  have hms : ms = marks X D A (X.start j) := markers_eq _ _ _ _
  let p := hits X ms
  let yes := xs.filter p
  let rest := xs.filter fun i => !p i
  have hm : ms.length < 2 ^ levels (b*s*s) := by
    rw [hms]
    exact (marks_length (X.start j) h.changes).trans_lt
      (marks_fit (Nat.mul_pos (Nat.mul_pos hb hs) hs))
  have hh : Hit X ms yes := fun i hi => hits_iff.mp (List.mem_filter.mp hi).2
  let g := balanced X b s (levels (b*s*s)) ms yes
  have hgood : Correct X b s yes g ∧ Peak X (budget (b*s*s)) g.residual :=
    balanced_correct hb hs _ (hms ▸ marks_sorted _ _ _ _) hm hh
  obtain ⟨hg,hpeak⟩ := hgood
  let B := g.residual.toFinset
  have hB (i : ι) (hi : i ∈ B) : i ∈ yes := hg.residual_mem (List.mem_toFinset.mp hi)
  have hn := (hg.perm.nodup_iff.mpr (h.nodup.filter p)).of_append_left
  let r := layers X b s (levels (b*s*s)) ms yes (vacant b (live X (X.start j) P))
  have hl : (jobs r).Perm g.residual ∧ Valid X b (cap b s) (P++r) :=
    layers_valid hb hs hn h.left
      (fun i hi hi' => h.fresh i (List.mem_filter.mp hi).1
        (List.mem_toFinset.mpr (by rw [jobs_add]; exact List.mem_append_left _ hi')))
      (fun w i hi hit => h.uniform _ _ ⟨i,(List.mem_filter.mp hi).1,hit⟩
        ⟨j,List.mem_cons_self ..,X.active_start j⟩)
  have hap : (jobs Q).Disjoint (jobs (P++r)) := by
    intro i hi hi'
    rw [jobs_add,List.mem_append] at hi'
    rcases hi' with hi' | hi'
    · exact h.apart hi' hi
    have hym := hg.residual_mem (hl.1.mem_iff.mp hi')
    exact h.fresh i (List.mem_filter.mp hym).1
      (List.mem_toFinset.mpr (by rw [jobs_add]; exact List.mem_append_right _ hi))
  have hkey (i : ι) (hi : i ∈ rest) (t : ℚ) (ha : X.Active i t) :
      key ms t = key ms (X.start i) := by
    apply avoid_key _ ha
    intro m hmem hac
    have hey : p i = true := hits_iff.mpr ⟨m,hmem,hac⟩
    have hno := (List.mem_filter.mp hi).2
    simp [hey] at hno
  have hpm : X.start j ∈ ms := by rw [hms]; exact marks_progress _ _ _ _
  have hsml : rest.length < xs.length := shorter (i := j)
    (List.mem_cons_self ..) (hits_iff.mpr ⟨X.start j,hpm,X.active_start j⟩)
  change Branch X b s P Q xs ((r,g.ordinary),ms,rest)
  refine ⟨⟨yes,⟨(hl.1.append_right _).trans hg.perm,hg.sized,?_⟩,
    List.filter_append_perm p xs⟩,hsml,h.right.join hl.2 hap,hkey,?_⟩
  · intro t
    change s * (committed X b t g.ordinary + units _ (jobs r)) ≤ _
    rw [units_perm _ hl.1]
    exact hg.load t
  change ∀ (k : List ℚ) (zs : List ι), zs.Sublist rest →
    (∀ i ∈ zs, key ms (X.start i) = k) → Node X b s Q (P++r) zs
  intro k zs hy hk
  have hend : ∀ i ∈ changing X A D, X.start i ∈ ms ∧ X.stop i ∈ ms := by
    rw [hms]
    exact marks_endpoints _
  have hv : (changing X (A ∪ B) (gap D ms k)).card ≤ 2*budget (b*s*s) :=
    gap_bound k hend (fun i hi => hh i (hB i hi)) hpeak.here_le
  have he : (jobs (Q++(P++r))).toFinset = A ∪ B := by
    have hr : (jobs r).toFinset = B := by
      ext i
      exact List.mem_toFinset.trans (hl.1.mem_iff.trans List.mem_toFinset.symm)
    simp only [A,jobs_add,List.toFinset_append,hr]
    rw [← union_assoc,union_comm (jobs Q).toFinset]
  have sub (t : ℚ) (ht : support X zs t) : gap D ms k t := by
    obtain ⟨i,hi,ha⟩ := ht
    have hi' := hy.subset hi
    exact ⟨⟨i,(List.mem_filter.mp hi').1,ha⟩,(hkey i hi' t ha).trans (hk i hi)⟩
  refine ⟨(h.nodup.filter _).sublist hy,h.right,hl.2,hap,?_,?_,?_⟩
  · rw [he]
    intro i hi hmem
    obtain ⟨hi',hno⟩ := List.mem_filter.mp (hy.subset hi)
    rcases mem_union.mp hmem with hmem | hmem
    · exact h.fresh i hi' hmem
    have hey : p i = true := (List.mem_filter.mp (hB i hmem)).2
    simp [hey] at hno
  · intro t u ht hu
    apply live_same
    intro i hi
    have hiA : i ∈ A := List.mem_toFinset.mpr (by rw [jobs_add]; exact List.mem_append_right _ hi)
    have hsame (v w : ℚ) (hv : gap D ms k v) (hw : gap D ms k w) (ha : X.Active i v) :
        X.Active i w := by
      by_contra hn
      exact unchanged hiA hend (mem_changing.mpr ⟨mem_touching.mpr ⟨hiA,v,hv,ha⟩,
        fun hall => hn (hall w hw)⟩)
    exact ⟨hsame t u (sub _ ht) (sub _ hu),hsame u t (sub _ hu) (sub _ ht)⟩
  · rw [he]
    exact (card_le_card (restrict_changes fun i hi t ha => sub t ⟨i,hi,ha⟩)).trans hv

end DSA.Box.Fine
