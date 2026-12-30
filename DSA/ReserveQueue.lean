/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveAdaptive

/-!
# Gap transfers for a family of paths

One set of draws is fixed before evaluating any slot. A path supplies the
stop or continuation decisions on address atoms, the potential deposits
in cells and local demand data. Both the changes in the population and
the capacities made available by freezing are computed along the path.
-/

@[expose] public section

namespace DSA.Reserve

open Finset DSA.Parameters

variable {D S : ℕ} {A X T : Type*}

namespace Measurement

abbrev Path (A X T : Type*) (D : ℕ) := List (Measurement A X T D × T)

def finish (a : A → Status D) : Path A X T D → A → Status D
  | [] => a
  | (b,_) :: tail => finish (b.after a) tail

variable [Fintype A] [DecidableEq X]

def read (mass : A → ℚ) (a : A → Status D) : Path A X T D → List (Sample ℚ X T D × T)
  | [] => []
  | (b,t) :: tail => (b.sample a mass,t) :: read mass (b.after a) tail

/-- At each step both the geometric inequalities and representative
comparisons must be available. The next state follows from the actions. -/
def Checked (cover : Sample ℚ X T D → Prop) (S : ℕ)
    (index : X → ℕ) (free : X → A → Bool) (mass : A → ℚ) (a : A → Status D) :
    Path A X T D → Prop
  | [] => True
  | (b,_) :: tail =>
    b.Geometry a mass S index free ∧ cover (b.sample a mass) ∧
      Checked cover S index free mass (b.after a) tail

theorem length_read (mass : A → ℚ) (a : A → Status D) (path : Path A X T D) :
    (read mass a path).length = path.length := by
  induction path generalizing a with
  | nil => rfl
  | cons bt tail ih =>
    obtain ⟨b,t⟩ := bt
    rw [read,List.length_cons,List.length_cons,ih]

variable {cover : Sample ℚ X T D → Prop} {index : X → ℕ}
    {free : X → A → Bool} {mass : A → ℚ} {a : A → Status D} {path : Path A X T D}

variable [Fintype X]

theorem Checked.account (h : Checked cover S index free mass a path)
    (hw : ∀ r, 0 ≤ mass r) (ht : ∀ b, cover b → WidthTests b (Scales.error S)) :
    Trace mass (Scales.allowed S index) (Scales.error S) a
      (read mass a path) (finish a path) ∧
    ∀ x, Release.Ledger mass (free x) x (Scales.allowed S index) (Scales.error S)
      a (read mass a path) (finish a path) := by
  induction path generalizing a with
  | nil => exact ⟨.nil _,fun _ => .nil _⟩
  | cons bt tail ih =>
    obtain ⟨b,t⟩ := bt
    rw [Checked] at h
    obtain ⟨hg,hc,hr⟩ := h
    obtain ⟨tr,l⟩ := ih hr
    have test := ht _ hc
    exact ⟨.cons (b.observed a mass) test (hg.charges hw) tr,
      fun x => .cons (b.observed a mass) test (hg.charges hw)
        (b.credit a mass hg.free_atom x) (l x)⟩

end Measurement

open Measurement Fixing

variable {G I E J B : Type*} [Fintype A] [Fintype X] [DecidableEq X]
  [Fintype T] [Nonempty T] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  [Fintype E] [Fintype J] [Fintype B]

/-- Row variates for all scales, in the order in which they are fixed. -/
abbrev Draws (D : ℕ) (G I : Type*) :=
  Fin (stages D) → G → I → Fin (Draw.samples D)

/-- Cost of the gap transfers, conditional on geometric bounds and the
construction of the representative tests. For every path meeting those
checks one obtains common group vectors, cell capacities including the
home load, and the bound 2/(D+1) + 3p/S. The draws are fixed just once. -/
theorem gap_queue {first : Fin D} (hd : 1024 ≤ D) (hf : first.val = 0)
    (C : Draws D G I → Fin (stages D) → Collection G (Fin (Draw.samples D)) I E J B ℚ)
    (prior : ∀ s y z, (∀ t, t < s → y t = z t) → C y s = C z s)
    (hrows : Fintype.card I = rows (base D))
    (hdeg : ∀ y s e, ((C y s).groups e).card ≤ (base D)^10)
    (hdep : ∀ y s g, (univ.filter fun e => g ∈ (C y s).groups e).card ≤ (base D)^10)
    (htests : Fintype.card J ≤ (base D)^(2000*base D)) :
    ∃ y : Draws D G I, ∀ (mass : A → ℚ) (z : A → Fin (Draw.samples D))
      (index : X → ℕ) (free : X → A → Bool) (home : X → ℚ) (path : Path A X T D),
      (∀ r, 0 ≤ mass r) → ∑ r, mass r = 1 → path.length ≤ stages D →
      (∀ x, home x + (∑ r, if free x r then mass r else 0) ≤ Scales.w (base D) (index x)) →
      let start := fun r => Grid.start first (z r) r
      let cover := (Collection.combine (C y)).CoversSample
        (fun g => y g.1 g.2) (base D) (stages D)
      Checked cover (base D) index free mass start path →
        Scales.Assigned first (read mass start path) index home := by
  have hb := base_large hd
  have hp : stages D ≤ base D := by
    have h : 0 < stages D := Nat.pow_pos (by omega)
    exact (Nat.le_self_pow (by decide : 6 ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 10^6))
  obtain ⟨y,hy⟩ := Collection.adaptive (X := X) (T := T) (D := D) (S := base D) C prior
    (by omega) hp (by omega) hrows hdeg hdep htests
  refine ⟨y,?_⟩
  intro mass z index free home path hw h₁ hlen hhome
  dsimp only
  intro checked
  obtain ⟨tr,l⟩ := checked.account hw hy
  exact Scales.transfers hd hf hw h₁ (fun r => Grid.start_point first (z r) r)
    (by rwa [length_read]) tr free home l hhome

end DSA.Reserve
