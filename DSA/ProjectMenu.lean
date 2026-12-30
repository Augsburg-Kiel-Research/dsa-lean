/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectRoot

@[expose] public section

namespace DSA.Project
open Finset
open scoped Classical
noncomputable section

/-! The projected certificate for each part. Every large request
appears in every part. Its private entry has identical coordinates.
The loss at a slot is charged only in its own part. -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι} {p : Params}
  {y : ι → ℝ} {H : ℝ} {P : Partition X p y} {Q : Frame X p y H}
  {k : ℕ} {e : Entry ι} {i : ι} {t : ℚ}

namespace Partition
variable (P : Partition X p y)

def index (i : ι) := P.part (X.start i)

def localFamily (Q : Frame X p y H) (k : ℕ) : Family Q.toLayout where
  M := medium X p P.bad P.part k
  T := univ.filter (fun i => i ∉ P.bad ∧ X.height i ≤ p.h ∧ P.index i = k)
  middle := fun _ hi => ⟨(mem_medium.mp hi).2.1,(mem_medium.mp hi).2.2.1⟩
  small := fun _ hi => (mem_filter.mp hi).2.2.1

def request (k : ℕ) (i : ι) :=
  if p.η < X.height i ∨ (i ∉ P.bad ∧ P.index i = k) then X.height i else 0

theorem request_le (k : ℕ) (i : ι) : P.request k i ≤ X.height i := by
  unfold request
  split
  · exact le_rfl
  exact (X.pos _).le

theorem request_eq (Q : Frame X p y H) (k : ℕ) (i : ι) :
    let L := P.localFamily Q k
    bill X (large X p) i + L.ask (L.M.image Q.addr) Q.root i = P.request k i := by
  have he : i ∈ (P.localFamily Q k).jobs ((P.localFamily Q k).M.image Q.addr) ↔
      i ∈ medium X p P.bad P.part k :=
    ⟨fun h => (mem_filter.mp h).1,fun h => mem_filter.mpr ⟨h,mem_image_of_mem _ h⟩⟩
  dsimp only
  simp only [Family.ask,Family.pay,bill,he,mem_medium,mem_large,Family.bits,request]
  simp only [localFamily,mem_filter,mem_univ,true_and]
  simp only [index,Frame.root]
  rw [(Q.inRange i).portion_eq (Q.toLayout.proper i)]
  by_cases hl : p.η < X.height i
  · simp [hl,hl.not_ge,(p.hη.trans_lt hl).not_ge]
  have hs := le_of_not_gt hl
  rw [Q.exactSize i hs]
  by_cases ht : p.h < X.height i
  · simp [hl,hs,ht,ht.not_ge]
  simp [hl,ht,le_of_not_gt ht]

theorem request_loss (t : ℚ) :
    X.load t ≤ 3*p.b + mass X (P.request (P.part t)) t := by
  apply le_trans _ (add_le_add_left (P.peak t) _)
  rw [show X.live t ∩ P.bad = (X.live t).filter fun i => i ∈ P.bad by ext; simp,
    mass,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  by_cases hl : p.η < X.height i
  · have hh : i ∉ P.bad := fun h => hl.not_ge (P.nonlarge _ h)
    simp [request,hl,hh]
  by_cases hh : i ∈ P.bad
  · simp [request,hl,hh]
  have hs : P.index i = P.part t :=
    (P.stays i hh (le_of_not_gt hl) t (X.mem_live.mp hi)).symm
  simp [request,hh,hs]

end Partition

structure Menu (P : Partition X p y) (Q : Frame X p y H) where
  entries : ℕ → Finset (Entry ι)
  plan : ∀ k, Plan X p Q.anchor Q.zone (P.request k) p.N Q.cost (entries k)
  pin : ∀ k, ∀ i ∈ large X p, solo Q.toLayout (Frame.f p) i ∈ entries k

namespace Menu

theorem construct (P : Partition X p y) (Q : Frame X p y H) : Nonempty (Menu P Q) := by
  have h (k : ℕ) :=
    Q.initial (P.localFamily Q k) (Q.valid _ (P.bound k))
  choose E hE hL using h
  refine ⟨⟨E,fun k => ?_,hL⟩⟩
  rw [← funext (P.request_eq Q k)]
  exact hE k

variable (M : Menu P Q)

theorem served_le (k : ℕ) (i : ι) : served (M.entries k) i ≤ X.height i :=
  ((M.plan k).sub i).trans (P.request_le k i)

theorem restrict {k : ℕ} (h : X.height i ≤ p.η) (he : e ∈ M.entries k)
    (hg : 0 < e.gain i) : i ∉ P.bad ∧ P.index i = k := by
  have hh := hg.trans_le ((M.plan k).gain_sub he i)
  unfold Partition.request at hh
  split at hh
  next h' => exact h'.resolve_left h.not_gt
  exact (lt_irrefl _ hh).elim

theorem stays (h : X.height i ≤ p.η) (he : e ∈ M.entries k)
    (hg : 0 < e.gain i) (ht : X.Active i t) : P.part t = k := by
  obtain ⟨hi,hk⟩ := M.restrict h he hg
  exact (P.stays i hi h t ht).trans hk

theorem charge (t : ℚ) : X.load t ≤
    (3*p.b + Q.cost) + mass X (served (M.entries (P.part t))) t := by
  linarith [P.request_loss t,(M.plan (P.part t)).loss t]

theorem private_zero (he : e ∈ M.entries k) (h : ¬e.shared) (hi : X.height i ≤ p.h) :
    e.gain i = 0 := by
  have hh := (M.plan k).good e he
  obtain ⟨j,hj,_,hj'⟩ := hh.single h
  refine le_antisymm (le_of_not_gt ?_) (hh.nonneg i)
  intro hg
  exact hj.not_ge (hj' _ hg ▸ hi)

theorem shared_small (he : e ∈ rooms (M.entries k)) (hg : 0 < e.gain i) :
    X.height i ≤ p.η := by
  obtain ⟨he,hs⟩ := mem_filter.mp he
  obtain ⟨_,_,_,_,_,_,hh,_⟩ := ((M.plan k).good e he).room hs
  exact hh _ hg

end Menu

end
end DSA.Project
