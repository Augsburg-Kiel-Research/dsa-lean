/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ContactSlots
public import DSA.BoxAggregate

@[expose] public section

/-!
# Put marked medium jobs in a separate strip

The boxing theorem accepts any upper bound on the peak, so we can
use a directly without adding dummy requests.
-/
namespace DSA.Batch
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {X : Instance ι} {p : Params}

structure Strip (X : Instance ι) (I : Finset ι) (T : ℝ) where
  y : ι → ℝ
  bounds : ∀ i ∈ I, 0 ≤ y i ∧ y i + X.height i ≤ T
  sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → X.Meet i j →
    Separate (y i) (X.height i) (y j) (X.height j)

omit [Fintype ι] in
theorem strip {a L : ℚ} (ha : 0 < a) (ha' : a ≤ 1) (I : Finset ι)
    (hl : ∀ t, total X (active X I t) ≤ L)
    (hh : ∀ i ∈ I, X.height i ≤ Box.rho a * L) :
    Nonempty (Strip X I ((1+(a:ℝ))*L)) := by
  let Y := Box.Ordinary.restrictTo X I
  have hp : Y.peak ≤ L := by
    apply Instance.peak_le
    intro t
    apply Rat.cast_le (K := ℝ) |>.mp
    rw [Box.load_eq]
    change (↑(Box.Availability.load Y (fun i => X.height i) t) : ℝ) ≤ _
    rw [Box.Ordinary.restrict_load X I X.height]
    exact (map_sum (Rat.castHom ℝ) _ _).le.trans (hl t)
  obtain ⟨z,hz⟩ := Box.small_requests Y ha ha' hp (fun i => hh _ i.property)
  refine ⟨fun i => if hi : i ∈ I then (z ⟨i,hi⟩:ℝ) else 0,?_,?_⟩
  · intro i hi
    rw [dite_eq_left hi]
    exact ⟨hz.bottom _,by simpa [Y,Box.Ordinary.restrictTo] using hz.top ⟨i,hi⟩⟩
  · intro i hi j hj hn hm
    rw [dite_eq_left hi,dite_eq_left hj]
    exact hz.sep ⟨i,hi⟩ ⟨j,hj⟩ (fun e => hn (congrArg Subtype.val e)) hm

namespace Contact

def Narrow (p : Params) := 2*p.W ≤ p.a^2*Box.rho p.a

theorem Narrow.width (h : Narrow p) : p.W ≤ p.a := by
  have he : 1 ≤ (Box.order p.a:ℚ) := by
    exact_mod_cast ((by decide : 1 ≤ 32).trans (Box.order_ge p.pos (by linarith [p.lim])))
  have hd := one_le_pow₀ he (n := 7)
  have hr : Box.rho p.a ≤ 1 :=
    div_le_one_of_le₀ (by linarith [p.lim]) (by positivity)
  unfold Narrow at h
  nlinarith [mul_le_of_le_one_right (sq_nonneg p.a) hr,p.pos,p.lim]

variable {m : Finset ι}

theorem separate_medium (hw : Narrow p) (h : ∀ t, charge p X m t ≤ p.a) :
    Nonempty (Strip X (medium p X ∩ m) ((1+(p.a:ℝ))*p.a)) := by
  apply strip p.pos (by linarith [p.lim])
  · intro t
    apply le_trans _ (h t)
    unfold charge
    have hs : 0 ≤ total X (active X (small p X ∩ m) t) := X.mass_nonneg _
    have := Rat.cast_pos (K := ℝ) |>.mpr p.wp
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left hs) (by positivity)
  · intro i hi
    have hh := (mem_filter.mp (mem_inter.mp hi).1).2.2
    exact hh.le.trans ((div_le_iff₀ p.pos).mpr (by unfold Narrow at hw; linarith))

end Contact
end
end DSA.Batch
