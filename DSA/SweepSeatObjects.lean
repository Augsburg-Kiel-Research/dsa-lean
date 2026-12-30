/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepSeatAddress
public import DSA.BoxLayout

@[expose] public section

/-!
# Rejoining large requests, flexible individuals and boxes

The loss estimates concern the flexible requests. Every large request
keeps its explicit location. The compatibility proof below uses the
active comparison witnesses for both individuals and integral boxes.
-/
namespace DSA.Parameters.Trial
open Finset Reserve.Scales DSA.Time DSA.Sweep.Seats DSA.Address

variable {ι γ : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H)

def largeJobs := univ.filter fun i => band (base D) 0 ≤ T.rounded.height i

theorem mem_largeJobs (i : ι) : i ∈ T.largeJobs ↔ i ∉ T.root.jobs := by
  simp [largeJobs,flexible]

abbrev Object (γ : Type) := ↥(T.largeJobs) ⊕ ↥(T.individuals T.root) ⊕ γ

def objects (Y : Instance γ) : Instance (T.Object γ) :=
  Box.combine (Box.Ordinary.restrictTo T.rounded T.largeJobs)
    (Box.combine (Box.Ordinary.restrictTo T.rounded (T.individuals T.root)) Y)

abbrev Dest (D : ℕ) := Fin (Fintype.card (Shared D))

noncomputable def location (a x : ι → Choice D) (f : γ → Dest D) :
    T.Object γ → Choice D :=
  Sum.elim (fun i => a i) (Sum.elim (fun i => x i) (fun b => shared D (f b)))

variable [Fintype γ] {T} {g : Ranked ι → Choice D} {a x : ι → Choice D}
    {f : γ → Dest D} {Y : Instance γ}

abbrev Located (T : Trial X D H) (g : Ranked ι → Choice D)
    (Y : Instance γ) (x : ι → Choice D) (f : γ → Dest D) :=
  T.FlexibleObjects T.root g legal ok (shared D) (out D) Y (tau D ^ 18)
    (fun _ => roundingCost D) x f

end DSA.Parameters.Trial
