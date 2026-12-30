/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMRestoreSolver

@[expose] public section

namespace DSA.RAM.Peak.Restore
open Exact Exact.Term Block Machine.SweepTape
open scoped DSA.RAM.Block

/-! The grouping recursion sees only the tiny subtype, while its
certificate must refer to the full family. The lift keeps the host
and offset of every tiny request. -/

open DSA.Reduction Box.Ordinary Finset

variable {n d m : ℕ} {X : Instance (Fin n)} {ε τ : ℚ} {S : Finset (Fin n)}
    {γ : Type} {Y : Instance γ}

def atUniv (i : ↥S) : ↥(univ : Finset ↥S) := ⟨i,mem_univ i⟩

theorem subtype_expansion (ht : 0 < τ) (l : Box.Layout (restrictTo X S) τ univ Y) :
    Sweep.Expansion (restrictTo X S) Y (1+τ) (l.host ∘ atUniv) (l.offset ∘ atUniv) := by
  refine ⟨by positivity,fun i => l.lifetime (atUniv i),fun i => l.within (atUniv i),?_⟩
  intro i j hne hm he
  exact l.sep (atUniv i) (atUniv j) (fun h => hne (congrArg Subtype.val h)) hm he

theorem subtype_compressed [Fintype γ] (ht : 0 < τ)
    (hc : Box.Compressed (restrictTo X S) τ univ Y) : Box.Compressed X τ S Y := by
  obtain ⟨l⟩ := hc.layout
  exact liftCompressed hc (subtype_expansion ht l)

variable [Nonempty (Fin n)]

def selected (X : Instance (Fin n)) (d : ℕ) :=
  small (normalized X d) (degree d)
def tolerance (d : ℕ) := Parameters.tau (degree d)
def restricted (X : Instance (Fin n)) (d : ℕ) :=
  restrictTo (normalized X d) (selected X d)

theorem tolerance_pos (hd : 0 < d) : 0 < tolerance d := Parameters.tau_pos (large hd)

theorem full_packet [Fintype γ] (he : 0 < ε) (hd : 1/ε ≤ d)
    (hc : Box.Compressed (normalized X d) (tolerance d) (selected X d) Y)
    (l : Box.Layout (normalized X d) (tolerance d) (selected X d) Y)
    (id : Labels (normalized X d) (degree d) γ ≃ Fin m) :
    PacketSpec (normalized X d) (Near.quarter d) (projection l id) :=
  packet (Near.quarter_le he hd).1 (normalized_peak _) hc l id

theorem lift_packet [Fintype γ] (he : 0 < ε) (hd : 1/ε ≤ d)
    (hc : Box.Compressed (restricted X d) (tolerance d) univ Y)
    (l : Box.Layout (restricted X d) (tolerance d) univ Y)
    (id : Labels (normalized X d) (degree d) γ ≃ Fin m) :
    let ht := tolerance_pos (show 0 < d by exact_mod_cast (one_div_pos.mpr he).trans_le hd)
    PacketSpec (normalized X d) (Near.quarter d)
      (projection (liftLayout (subtype_expansion ht l)) id) :=
  full_packet he hd (subtype_compressed (tolerance_pos
    (by exact_mod_cast (one_div_pos.mpr he).trans_le hd)) hc) _ id

def Certified (X : Instance (Fin n)) (ε : ℚ) (hd : 0 < d)
    (Y : Instance γ) :=
  ∀ (l : Box.Layout (restricted X d) (tolerance d) univ Y)
    {m : ℕ} (id : Labels (normalized X d) (degree d) γ ≃ Fin m),
    let A := projection (liftLayout (subtype_expansion (tolerance_pos hd) l)) id
    PacketSpec (normalized X d) (Near.quarter d) A ∧
    (∀ (c : Encoding X d A) (U : ℕ), c.Fits U → Combined X ε A hd c U) ∧
    Combined X ε A hd (shortCode X A hd) (scaleLimit n d)

theorem certified [Fintype γ] (he : 0 < ε) (h1 : ε ≤ 1) (hd : 1/ε ≤ d)
    (hc : Box.Compressed (restricted X d) (tolerance d) univ Y) :
    Certified X ε (show 0 < d by exact_mod_cast (one_div_pos.mpr he).trans_le hd) Y := by
  intro l m id
  have h := lift_packet he hd hc l id
  exact ⟨h,fun c _ hu => combined he h1 hd h c hu,abbreviated he h1 hd h⟩

end DSA.RAM.Peak.Restore
