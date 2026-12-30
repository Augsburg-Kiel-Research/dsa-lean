/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveGapLoads

/-!
# Reserve along a slot in the trial

Each step computes the next state, the transfer group of every newly
charged request, and the set of requests remaining at home. No release
ledger or geometric bounds on individual charges are required as inputs.
-/

@[expose] public section

namespace DSA.Parameters.Trial

open Finset Reserve Time

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H) (y : ι → ℚ)

noncomputable def survivors :
    T.State y → (Ranked ι → Bool) → List (Frame D) → Ranked ι → Bool
  | _,keep,[] => keep
  | a,keep,f :: fs =>
    survivors (T.advance y f.depth f.stops a) (T.remain y f a keep) fs

variable {T y} {a : T.State y} {keep : Ranked ι → Bool} {fs : List (Frame D)}
    {t : ↥T.root.times} {q : Ranked ι}

theorem survivors_subset (hq : T.survivors y a keep fs q) : keep q := by
  induction fs generalizing a keep with
  | nil => exact hq
  | cons f fs ih =>
    rw [survivors] at hq
    exact (mem_remain.mp (ih hq)).1

namespace Witness

variable (h : T.Witness y)

abbrev Samples (T : Trial X D H) := List (Sample ℚ (Address.Cell D) T.Slot D × T.Slot)

noncomputable def walk (t : ↥T.root.times) :
    T.State y → (Ranked ι → Bool) → List (Frame D) → Samples T
  | _,_,[] => []
  | a,keep,f :: fs =>
    (((h.measure f a keep).sample a.value (T.mesh y).mass),some t) ::
      walk t (T.advance y f.depth f.stops a) (T.remain y f a keep) fs

theorem walk_length (t : ↥T.root.times) (a : T.State y) (keep : Ranked ι → Bool)
    (fs : List (Frame D)) : (h.walk t a keep fs).length = fs.length := by
  induction fs generalizing a keep with
  | nil => rfl
  | cons f fs ih => rw [walk,List.length_cons,ih,List.length_cons]

/-- The outstanding numerical comparisons are precisely the width of
the omitted subsets and the old-index and virtual survival tests. -/
def Estimates : T.State y → (Ranked ι → Bool) → List (Frame D) → Prop
  | _,_,[] => True
  | a,keep,f :: fs =>
    T.SmallExclusion y f a ∧
    WidthTests ((h.measure f a keep).sample a.value (T.mesh y).mass) (Scales.error (base D)) ∧
    Estimates (T.advance y f.depth f.stops a) (T.remain y f a keep) fs

variable {h}

theorem Estimates.account (he : h.Estimates a keep fs)
    (ht : ∀ f ∈ fs, t.val ∈ f.times)
    {home : Finset (Ranked ι)} (hh : home ⊆ T.rankedAt T.root t.val)
    (hs : ∀ q ∈ home, T.survivors y a keep fs q) :
    ∃ z, Trace (T.mesh y).mass (Scales.allowed (base D) (fun c : Address.Cell D => c.1.val))
        (Scales.error (base D)) a.value (h.walk t a keep fs) z ∧
      ∀ c, Release.Ledger (T.mesh y).mass (T.freeBit y home c) c
        (Scales.allowed (base D) (fun c : Address.Cell D => c.1.val))
        (Scales.error (base D)) a.value (h.walk t a keep fs) z := by
  induction fs generalizing a keep with
  | nil => exact ⟨_,.nil _,fun _ => .nil _⟩
  | cons f fs ih =>
    rw [Estimates] at he
    obtain ⟨hex,test,he⟩ := he
    simp only [survivors] at hs
    obtain ⟨z,tr,led⟩ := ih he (fun g hg => ht g (List.mem_cons_of_mem _ hg)) hs
    have hg := h.geometry keep hex (ht f (List.mem_cons_self ..)) hh
      (fun q hq => (mem_remain.mp (survivors_subset (hs q hq))).2)
    have hc := hg.charges (fun x => ((T.mesh y).mass_pos x).le)
    have ho := (h.measure f a keep).observed a.value (T.mesh y).mass
    rw [← h.measure_after f a keep] at tr led
    exact ⟨z,.cons ho test hc tr, fun c => .cons ho test hc
      ((h.measure f a keep).credit a.value (T.mesh y).mass hg.free_atom c) (led c)⟩

theorem Estimates.assign {first : Fin D} (hf : first.val = 0)
    (ha : ∀ x, (a.value x).point = .available first)
    (he : h.Estimates a keep fs) (ht : ∀ f ∈ fs, t.val ∈ f.times)
    (hlen : fs.length ≤ stages D)
    {home : Finset (Ranked ι)} (hh : home ⊆ T.rankedAt T.root t.val)
    (hs : ∀ q ∈ home, T.survivors y a keep fs q) :
    Scales.Assigned first (h.walk t a keep fs) (fun c => c.1.val) (T.homeMass y home) := by
  obtain ⟨z,tr,led⟩ := he.account ht hh hs
  exact Scales.transfers T.large hf (fun x => ((T.mesh y).mass_pos x).le)
    (T.mesh y).total ha (by rwa [walk_length]) tr _ _ led (fun c => h.local_capacity c hh)

end Witness
end DSA.Parameters.Trial
