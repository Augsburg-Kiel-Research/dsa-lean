/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveTrialPath

/-!
# Fractions of individual trial requests

A transferred request is assigned at the first qualifying step. Its
fraction in each destination is computed from the inventory at the
entrance to that node. The same vector describes the charge at any slot.
-/

@[expose] public section

namespace DSA.Parameters.Trial.Witness

open Finset Reserve Time

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {y : ι → ℚ} (h : T.Witness y)

abbrev Balance (D : ℕ) := Inventory ℚ (Address.Cell D) D

noncomputable def bill (a : T.State y) (keep : Ranked ι → Bool) (f : Frame D) :=
  ((h.measure f a keep).sample a.value (T.mesh y).mass).step

noncomputable def weightAt :
    T.State y → (Ranked ι → Bool) → List (Frame D) → Balance D → Ranked ι → Address.Shared D → ℚ
  | _,_,[],_,_,_ => 0
  | a,keep,f :: fs,L,q,c =>
    Option.elim (T.send y f a keep q) 0 (fun u => share L u c) +
      weightAt (T.advance y f.depth f.stops a) (T.remain y f a keep) fs
        (Reserve.advance (Scales.error (base D)) L (h.bill a keep f)) q c

variable {a : T.State y} {keep : Ranked ι → Bool} {fs : List (Frame D)}
    {t : ↥T.root.times} {q : Ranked ι}

theorem weight_off (hn : ¬ keep q) (L : Balance D) (c : Address.Shared D) :
    h.weightAt a keep fs L q c = 0 := by
  induction fs generalizing a keep L with
  | nil => rfl
  | cons f fs ih =>
    rw [weightAt,ih (a := T.advance y f.depth f.stops a)
      (fun hh => hn (mem_remain.mp hh).1)]
    simp [send,hn]

theorem weight_home (hq : T.survivors y a keep fs q) (L : Balance D) (c : Address.Shared D) :
    h.weightAt a keep fs L q c = 0 := by
  induction fs generalizing a keep L with
  | nil => rfl
  | cons f fs ih =>
    rw [survivors] at hq
    have hh := survivors_subset hq
    rw [remain,Bool.and_eq_true,Option.isNone_iff_eq_none] at hh
    rw [weightAt,ih hq,hh.2]
    simp

theorem cost_eq (ht : ∀ f ∈ fs, t.val ∈ f.times) (a : T.State y) (keep : Ranked ι → Bool)
    (L : Balance D) (c : Address.Shared D) :
    cost (Scales.error (base D)) c L ((h.walk t a keep fs).map (fun bt => bt.1.step))
        (Sample.traceDemand (h.walk t a keep fs)) =
      ∑ q ∈ T.rankedAt T.root t.val, T.rounded.height q.label * h.weightAt a keep fs L q c := by
  induction fs generalizing a keep L with
  | nil => simp [walk,cost,weightAt]
  | cons f fs ih =>
    rw [walk,List.map_cons,cost,Sample.traceDemand,h.charge_eq f a keep t (ht f (by simp))]
    simp only [Sample.traceDemand]
    rw [ih (fun g hg => ht g (List.mem_cons_of_mem _ hg)),← sum_add_distrib]
    apply sum_congr rfl
    intro q _
    rw [weightAt,mul_add]
    rfl

theorem group_of_transfer (ht : ∀ f ∈ fs, t.val ∈ f.times)
    (hq : q ∈ T.rankedAt T.root t.val) (hk : keep q) (hn : ¬ T.survivors y a keep fs q)
    (L : Balance D) :
    ∃ pre post u, ((h.walk t a keep fs).map (fun bt => bt.1.step)) = pre ++ post ∧
      T.rounded.height q.label ≤ Scales.β (base D) * Scales.w (base D) (u : Fin D).val ∧
      ∀ c, h.weightAt a keep fs L q c =
        share (enter (Scales.error (base D)) L pre) u c := by
  induction fs generalizing a keep L with
  | nil => exact (hn hk).elim
  | cons f fs ih =>
    rw [survivors] at hn
    cases he : T.send y f a keep q with
    | none =>
      have hr : T.remain y f a keep q := by simp [remain,hk,he]
      obtain ⟨pre,post,u,eq,hs,hw⟩ :=
        ih (fun g hg => ht g (List.mem_cons_of_mem _ hg)) hr hn
          (Reserve.advance (Scales.error (base D)) L (h.bill a keep f))
      refine ⟨h.bill a keep f :: pre,post,u,?_,hs,fun c => ?_⟩
      · rw [walk,List.map_cons,eq]; rfl
      · rw [weightAt,he,Option.elim_none,zero_add,hw]; rfl
    | some u =>
      have hr : ¬ T.remain y f a keep q := by simp [remain,he]
      refine ⟨[],_,u,rfl,h.sent_size (ht f (by simp)) hq he,fun c => ?_⟩
      rw [weightAt,h.weight_off hr,he,Option.elim_some,add_zero]
      rfl

/-- The actual transfer vector for an individual ranked request at a
slot, with all earlier charges and deposits already accounted for. -/
noncomputable def fraction (first : Fin D) (a : T.State y)
    (keep : Ranked ι → Bool) (fs : List (Frame D)) (q : Ranked ι) :=
  h.weightAt a keep fs (seed first (Scales.error (base D))) q

variable {h} {first : Fin D}

theorem Estimates.fractions (he : h.Estimates a keep fs)
    (hf : first.val = 0) (ha : ∀ x, (a.value x).point = .available first)
    (ht : ∀ f ∈ fs, t.val ∈ f.times) (hlen : fs.length ≤ stages D)
    (hq : q ∈ T.rankedAt T.root t.val) (hk : keep q) (hn : ¬ T.survivors y a keep fs q) :
    (∀ c, 0 ≤ h.fraction first a keep fs q c) ∧
    (∑ c, h.fraction first a keep fs q c) = 1 ∧
    (∀ c, 0 < h.fraction first a keep fs q (some c) →
      Address.legal (T.rounded.height q.label) (.inl (some c))) := by
  have asg := he.assign hf ha ht hlen (home := ∅) (empty_subset _) (by simp)
  obtain ⟨pre,post,u,eq,hs,hw⟩ := h.group_of_transfer ht hq hk hn
    (seed first (Scales.error (base D)))
  have heq : h.fraction first a keep fs q =
      Reserve.fractions first (Scales.error (base D)) pre u := funext hw
  rw [heq]
  exact asg.1 pre post eq u _ hs

theorem Estimates.capacity (he : h.Estimates a keep fs)
    (hf : first.val = 0) (ha : ∀ x, (a.value x).point = .available first)
    (ht : ∀ f ∈ fs, t.val ∈ f.times) (hlen : fs.length ≤ stages D)
    {home : Finset (Ranked ι)} (hh : home ⊆ T.rankedAt T.root t.val)
    (hs : ∀ q ∈ home, T.survivors y a keep fs q) (c : Address.Cell D) :
    T.homeMass y home c + (∑ q ∈ T.rankedAt T.root t.val,
      T.rounded.height q.label * h.fraction first a keep fs q (some c)) ≤ Address.cellWidth c := by
  have hb := (he.assign hf ha ht hlen hh hs).2.1 c
  rw [Sample.allocated, h.cost_eq ht] at hb
  exact hb

theorem Estimates.overflow (he : h.Estimates a keep fs)
    (hf : first.val = 0) (ha : ∀ x, (a.value x).point = .available first)
    (ht : ∀ f ∈ fs, t.val ∈ f.times) (hlen : fs.length ≤ stages D) :
    (∑ q ∈ T.rankedAt T.root t.val, T.rounded.height q.label * h.fraction first a keep fs q none) ≤
      2 / ((D : ℚ) + 1) + 3 * (stages D : ℚ) * (1 / (base D : ℚ)) := by
  have hb := (he.assign hf ha ht hlen (home := ∅) (empty_subset _) (by simp)).2.2
  rw [Sample.allocated,h.cost_eq ht] at hb
  exact hb

end DSA.Parameters.Trial.Witness
