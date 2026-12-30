/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepSeatOwners
public import DSA.TimeVirtual

@[expose] public section

/-!
# Charging exactly the active virtual copies

At a given slot the nonempty child is unique. The credit at that
level equals the load of the active virtual copies of that level.
Summing the equalities identifies the charges with the comparison
family on which the grid construction operates.
-/
namespace DSA.Sweep.Seats.System

open Finset DSA.Time

variable {ι δ : Type} (T : System ι δ)

/-- Only placements of virtual requests matter to restoration. -/
def Matches (p : ℕ) (g : Ranked ι → δ) : Prop :=
  ∀ i d U V, Ranked.Valid T.X T.α T.a T.R (p+1) ⟨i,d,U,some V⟩ →
    T.virtual d V i = g ⟨i,d,U,some V⟩

/-- A list of exactly the requests active at t in the comparison. -/
def Current (p : ℕ) (t : ℚ) (Q : Finset (Ranked ι)) : Prop :=
  ∀ q, q ∈ Q ↔ Ranked.Valid T.X T.α T.a T.R (p+1) q ∧ Ranked.Active T.X q t

variable {T} {p d : ℕ} {t : ℚ} {Q : Finset (Ranked ι)} {g : Ranked ι → δ}

def copies (Q : Finset (Ranked ι)) (d : ℕ) :=
  Q.filter fun q => q.copy.isSome ∧ q.depth = d

theorem child_of_copy (hq : T.Current p t Q) {q : Ranked ι} (h : q ∈ copies Q d) :
    ∃ U V, T.atLevel d U ∧ T.Child U V ∧ t ∈ V.times ∧
      q = ⟨q.label,d,U,some V⟩ := by
  obtain ⟨i,e,U,_|V⟩ := q
  · simp [copies] at h
  · obtain ⟨hm, _, he⟩ := mem_filter.mp h
    obtain ⟨hh, ht⟩ := (hq _).mp hm
    change e = d at he
    subst e
    exact ⟨U, V, hh.2.1.node, hh.2.2.2.2.1, ht, rfl⟩

theorem copy_credit (hq : T.Current p t Q) (hg : T.Matches p g) (hd : d < p) (w : δ → ℚ) :
    T.supplied d t w = ∑ q ∈ copies Q d, T.X.height q.label * w (g q) := by
  classical
  by_cases hn : ∃ V, T.atLevel (d+1) V ∧ t ∈ V.times
  · obtain ⟨V, hv, ht⟩ := hn
    obtain ⟨U, hu, hc⟩ := level_next.mp hv
    rw [T.supplied_eq w hu hc ht]
    let B := fun A => (touching T.X A V.times).filter (covers T.X V.times)
    let L := layer hu
    have dis : Disjoint (B L.big) (B L.tiny) :=
      L.disjoint.mono ((filter_subset _ _).trans (filter_subset _ _))
        ((filter_subset _ _).trans (filter_subset _ _))
    let copy := fun i => Ranked.mk i d U (some V)
    have hvalid (i : ι) : i ∈ B L.big ∪ B L.tiny ↔
        Ranked.Valid T.X T.α T.a T.R (p+1) (copy i) := by
      have mem (A : Finset ι) :
          i ∈ B A ↔ i ∈ A ∧ covers T.X V.times i := by
        rw [show B A = _ from rfl, mem_filter, touching, mem_filter]
        exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1, t, ht, h.2 _ ht⟩, h.2⟩⟩
      rw [mem_union, mem, mem]
      unfold L copy
      rw [big_iff, tiny_iff, Ranked.virtual_iff hu (Nat.succ_lt_succ hd) hc]
      unfold covers
      rcases lt_or_ge T.h₀ (T.X.height i) with h | h <;> tauto
    change (∑ i ∈ B L.big, T.X.height i * w (T.virtual d V i)) +
      (∑ i ∈ B L.tiny, T.X.height i * w (T.virtual d V i)) = _
    rw [← sum_union dis]
    refine sum_bij (fun i _ => copy i) ?_ ?_ ?_ ?_
    · intro i hi
      exact mem_filter.mpr ⟨(hq _).mpr ⟨(hvalid i).mp hi, ht⟩, rfl, rfl⟩
    · exact fun i _ j _ he => congrArg Ranked.label he
    · intro q hq'
      obtain ⟨P,W,hp,hc',ht',he⟩ := child_of_copy hq hq'
      obtain rfl := level_unique hu hp ((child_step hc).times ht) ((child_step hc').times ht')
      obtain rfl := child_unique hc hc' ht ht'
      refine ⟨q.label, (hvalid q.label).mpr ?_, he.symm⟩
      exact he ▸ ((hq q).mp (mem_filter.mp hq').1).1
    · intro i hi
      rw [hg i d U V ((hvalid i).mp hi)]
  · have he : copies Q d = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q h
      obtain ⟨U, V, hu, hc, ht, _⟩ := child_of_copy hq h
      exact hn ⟨V, level_next.mpr ⟨_,hu,hc⟩, ht⟩
    rw [supplied, T.atSlot_zero hn, he, sum_empty]

theorem all_copies (hq : T.Current p t Q) (hg : T.Matches p g) (w : δ → ℚ) :
    ∑ d ∈ range p, T.supplied d t w =
      ∑ q ∈ Q.filter (fun q => q.copy.isSome), T.X.height q.label * w (g q) := by
  let A := Q.filter fun q => q.copy.isSome
  have hm (q : Ranked ι) (h : q ∈ A) : q.depth ∈ range p := by
    obtain ⟨i,d,U,_|V⟩ := q
    · simp [A] at h
    · have hq' := ((hq _).mp (mem_filter.mp h).1).1
      exact mem_range.mpr (Nat.lt_of_succ_lt_succ hq'.2.2.1)
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro d hd
  rw [copy_credit hq hg (mem_range.mp hd)]
  simp [copies, A, filter_filter]

variable [Fintype δ] [DecidableEq δ]

theorem virtual_budget (hq : T.Current p t Q) (hg : T.Matches p g)
    (hα : T.α = 1/((p+1:ℕ):ℚ)) (cap : ∀ t, load T.X T.R.jobs t ≤ 1) (ht : t ∈ T.R.times)
    (w : δ → ℚ) (hw : ∀ j, 0 ≤ w j) :
    ∑ i ∈ active T.X T.R.jobs t, value (T.allocation i) w ≤
      (∑ q ∈ Q.filter (fun q => q.copy.isSome), T.X.height q.label * w (g q)) +
      (((T.H.card:ℚ)+1)*T.F + p*T.a)*w T.o := by
  rw [← all_copies hq hg]
  exact T.restored p hα cap ht w hw

/-- Each source separately. Ordinary cells receive no additional load,
while overflow receives the separate reserve budget. -/
theorem source_budget (hq : T.Current p t Q) (hg : T.Matches p g)
    (hα : T.α = 1/((p+1:ℕ):ℚ)) (cap : ∀ t, load T.X T.R.jobs t ≤ 1) (ht : t ∈ T.R.times)
    (j : δ) :
    ∑ i ∈ active T.X T.R.jobs t, T.allocation i j ≤
      (∑ q ∈ Q.filter (fun q => q.copy.isSome), if g q = j then T.X.height q.label else 0) +
      (if T.o = j then ((T.H.card:ℚ)+1)*T.F + p*T.a else 0) := by
  have h := virtual_budget hq hg hα cap ht (fun d => if d = j then 1 else 0)
    (fun d => by split <;> norm_num)
  simpa [value, mul_ite] using h

end DSA.Sweep.Seats.System
