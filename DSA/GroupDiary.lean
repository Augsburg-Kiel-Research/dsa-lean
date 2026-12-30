/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupFixed

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block


namespace Frames

variable {m n v : Mem} {I : Words} {B i j k l a d r x y h R N : ℕ}
    {u t : Fin 8} {o : Fin 3} {b : Bool}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Config ι B} {c : Call ι} {A : Finset ι}
open DSA.Machine.Boxing.Outer (Answer combine)
variable {Y Z : Answer}

variable {P Q : ℕ → Prop}

structure Fits (Y : Answer) (l N : ℕ) : Prop where
  jobs : Catalogue.amount Y + l ≤ N
  groups : Y.2.length + l ≤ N

theorem Fits.shrink (h : Fits Y l N) (e : k ≤ l) : Fits Y k N :=
  ⟨le_trans (Nat.add_le_add_left e _) h.jobs,le_trans (Nat.add_le_add_left e _) h.groups⟩

theorem Fits.step (h : Fits Y l N) (ha : Catalogue.amount Z + k ≤ l)
    (hb : Z.2.length + k ≤ l) : Fits (combine Y Z) k N := by
  obtain ⟨hj,hg⟩ := h
  constructor
  · rw [Catalogue.amount_combine]
    omega
  · simp only [combine,List.length_append]
    omega

theorem Fits.space (h : Fits Y l N) (ha : Catalogue.amount Z ≤ l)
    (hb : Z.2.length ≤ l) : SpaceFor Y Z N :=
  counts_fit ((Nat.add_le_add_left ha _).trans h.jobs) ((Nat.add_le_add_left hb _).trans h.groups)

theorem enough (h : Fits Y l N) : Y.1.length ≤ N ∧ Y.2.flatten.length ≤ N := by
  have := h.jobs
  unfold Catalogue.amount at this
  omega

theorem journal_keep (hj : Journal Y m) (h : Fits Y l N)
    (hr : ∀ i, 54 ≤ i → i ≤ 56 → n i = m i)
    (hc : ∀ d, 27 ≤ d → d ≤ 30 → ∀ i < N, n (loc d i) = m (loc d i)) : Journal Y n := by
  obtain ⟨ha,hb⟩ := enough h
  refine ⟨(hr _ (by decide) (by decide)).trans hj.residual,
    (hr _ (by decide) (by decide)).trans hj.groups,
    (hr _ (by decide) (by decide)).trans hj.total,?_,?_,?_,?_⟩
  · intro j hj'
    exact (hc _ (by decide) (by decide) j (hj'.trans_le (by simpa [markers]
      using ha))).trans (hj.first j hj')
  · intro j hj'
    exact (hc _ (by decide) (by decide) j (hj'.trans_le (by simpa [placement]
      using ha))).trans (hj.second j hj')
  · intro j hj'
    exact (hc _ (by decide) (by decide) j (hj'.trans_le (by simpa only [members,List.length_map]
      using hb))).trans (hj.third j hj')
  · intro j hj'
    exact (hc _ (by decide) (by decide) j (hj'.trans_le (by simpa [numberOf,Cohort.numbers_length]
      using hb))).trans (hj.fourth j hj')

theorem Below.log (h : Below x m n) (hx : afterTmp N R ≤ x) (hj : Journal Y m)
    (hf : Fits Y l N) : Journal Y n :=
  journal_keep hj hf (fun j ha hb => h.reg hx j (by omega) (by omega) (by omega))
    (fun d _ hb _ hi => h.col hx d (by omega) (small_slot hi _))

theorem log_zone (h : Preserves N R P Q m n) (hj : Journal Y m) (hf : Fits Y l N)
    (hp : ∀ j, 54 ≤ j → j ≤ 56 → ¬P j) (hq : ∀ j, 27 ≤ j → j ≤ 30 → ¬Q j) :
    Journal Y n :=
  journal_keep hj hf (fun j ha hb => h.reg j (by omega) (hp j ha hb))
    (fun d ha hb _ hi => h.col d (by omega) (hq d ha hb) (small_slot hi _))

theorem log_stable (h : Preserves C.N C.R recordRegs recordCols m n)
    (hg : Legal C r A c) (p : Payload C c 0 o m) : Payload C c 0 o n := by
  apply p.copy
  intro t i hi
  by_cases ht : t < 5
  · have hh : i = 0 := by rw [at_one ht] at hi;omega
    have hu := smallPort o t ht
    apply h.reg <;> unfold cell <;> first | omega | unfold recordRegs;omega
  · have hh : ∀ o t, 5 ≤ t → 143 ≤ start o t ∧ start o t ≤ 154 := by decide
    obtain ⟨ha,hb⟩ := hh o t (by omega)
    rw [origin o t (start o t-128) i (by omega)]
    exact h.col _ (by omega) (by unfold recordCols;omega)
      (by have := hi.trans_le (width_le (C.length hg.ready.records)
            (C.length hg.ready.tracks.nodup) t)
          unfold slots;omega)

end Frames
end DSA.RAM.Grouping
