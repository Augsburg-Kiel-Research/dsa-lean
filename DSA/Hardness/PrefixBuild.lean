/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.PrefixGrid
public import DSA.Hardness.PrefixPlace
public import DSA.Hardness.PrefixCount
public import DSA.Hardness.PrefixLoad

@[expose] public section

/-!
# The complete timed ternary prefix

Start with h merges and carry out d ordinary rounds. To make
the final unit a, the head portion starts with unit a times 3^d.
All request identities are distinct. Their time windows and heights
and the witness for completeness are computed by recursion.
-/

namespace DSA.Hardness.Prefix

structure Built where
  J : Type
  finite : Fintype J
  P : Prefix J
  y : J → ℕ

instance (b : Built) : Fintype b.J := b.finite

variable {a : ℕ}

def init (h : ℕ) (ha : 0 < a) : Built where
  J := Head.Timed.Id h
  finite := inferInstance
  P := head h ha
  y j := Head.Timed.home j * a

def grow (b : Built) (ha : 0 < a) : Built where
  J := b.P.Next
  finite := inferInstance
  P := b.P.extend ha
  y := b.P.home a b.y

def build (h : ℕ) : (d a : ℕ) → 0 < a → Built
  | 0, _, ha => init h ha
  | d+1, a, ha => grow (build h d (3*a) (by omega)) ha

def length (h d : ℕ) := (2*h+1)*3^d
def capacity (h d a : ℕ) := length h d * (7*a)
def largest (d a : ℕ) := 21*(a*3^d)

structure Spec (h d a : ℕ) (b : Built) : Prop where
  time : b.P.T = 5*h + 8*d
  jobs : 2*Fintype.card b.J + 7*(2*h+1) = 2*(1+9*h) + 7*length h d
  terminals : Fintype.card b.P.Last = length h d
  uniform : b.P.Uniform (7*a)
  max : b.P.heightBound (largest d a)
  attains : 0 < h → ∃ j, b.P.height j = largest d a
  grid : b.P.Grid (7*a) b.y
  fits : b.P.input.Fits (fun j => (b.y j : ℝ)) (capacity h d a : ℝ)
  full : ∀ t : ℕ, t ≤ b.P.T → b.P.input.load t = (capacity h d a : ℚ)

theorem init_spec (h : ℕ) (ha : 0 < a) : Spec h 0 a (init h ha) := by
  have hn : length h 0 = 2*h+1 := by simp [length]
  have hc : capacity h 0 a = Head.Timed.peak h a := by rw [capacity, hn]; rfl
  have hw : largest 0 a = 21*a := by simp [largest]
  constructor
  · rfl
  · change 2*Fintype.card (Head.Timed.Id h) + _ = _
    rw [Head.Timed.count,hn]
  · rw [hn]; exact head_card h ha
  · exact head_uniform h ha
  · rw [hw]
    exact fun j => Nat.mul_le_mul_right a (Head.Timed.sizes j).2
  · rw [hw]
    exact fun hh => ⟨Head.Timed.job ⟨0,hh⟩ .parent, rfl⟩
  · exact head_grid h ha
  · rw [hc]
    exact Head.Timed.intended h ha
  · rw [hc]
    exact Head.Timed.full h ha

theorem grow_spec {h d : ℕ} (b : Built) (ha : 0 < a) (s : Spec h d (3*a) b) :
    Spec h (d+1) a (grow b ha) := by
  have hn : length h (d+1) = 3*length h d := by unfold length; rw [pow_succ]; ring
  have hc : capacity h (d+1) a = capacity h d (3*a) := by unfold capacity; rw [hn]; ring
  have hw : largest (d+1) a = largest d (3*a) := by unfold largest; rw [pow_succ]; ring
  have hu : b.P.Uniform (21*a) := by rw [show 21*a = 7*(3*a) by omega]; exact s.uniform
  constructor
  · change b.P.T + 8 = _
    rw [s.time]; omega
  · change 2*Fintype.card b.P.Next + _ = _
    rw [next_card, s.terminals, hn]
    have := s.jobs
    omega
  · rw [hn, ← s.terminals]
    exact b.P.last_card ha
  · exact b.P.next_uniform ha
  · rw [hw]
    exact b.P.upper ha s.max (Nat.mul_le_mul_left _
      (le_trans (by omega : a ≤ 3*a) (Nat.le_mul_of_pos_right _ (by positivity))))
  · intro hh
    obtain ⟨j,hj⟩ := s.attains hh
    exact ⟨.inl j,hj.trans hw.symm⟩
  · apply b.P.extend_grid ha
    rw [show 21*a = 7*(3*a) by omega]
    exact s.grid
  · rw [hc]
    exact b.P.extend_fits ha hu s.fits
  · intro t ht
    rw [hc]
    exact (b.P.extend_load ha hu t ht).trans (s.full _ (min_le_right _ _))

theorem specification (h d : ℕ) (ha : 0 < a) : Spec h d a (build h d a ha) := by
  induction d generalizing a with
  | zero => exact init_spec h ha
  | succ d ih => exact grow_spec _ ha (ih (a := 3*a) (by omega))

theorem Spec.peak {h d : ℕ} {b : Built} (s : Spec h d a b) :
    b.P.input.peak = (capacity h d a : ℚ) := by
  refine le_antisymm ?_ ((s.full 0 (Nat.zero_le _)).symm.le.trans (b.P.input.load_le_peak _))
  have top := s.fits.peak_le
  exact_mod_cast top

/-- Dimensions and completeness for the basic prefix. The formula
for the request count includes the initial head and all waiting jobs.
It remains valid when there are no ordinary rounds. -/
theorem separating_prefix {z ℓ m r h : ℕ} (hz : z ≤ ℓ) (hpos : 0 < h)
    (hr : r = 3^z) (hh : 2*h+1 = r) (hm : 2*m-1 = 3^ℓ) (ha : 0 < a) :
    let b := build h (ℓ-z) a ha
    let B := 7*a
    let w := 3^(ℓ-z)*B
    let K := (2*m-1)*B
    b.P.T + 1 = 1+5*h+8*(ℓ-z) ∧ Fintype.card b.J = 7*m+r-7 ∧
    b.P.input.peak = (K : ℚ) ∧
    (∀ t : ℕ, t ≤ b.P.T → b.P.input.load t = (K : ℚ)) ∧
    b.P.heightBound (3*w) ∧ (∃ j, b.P.height j = 3*w) ∧
    b.P.Uniform B ∧ b.P.input.Fits (fun j => (b.y j : ℝ)) (K : ℝ) ∧
    ∃ e : b.P.Last ≃ Fin (2*m-1), ∀ j, b.y j.val = (e j).val*B ∧
      (b.P.red j.val = true ↔ (e j).val%2 = 0) := by
  intro b B w K
  have s : Spec h (ℓ-z) a b := specification _ _ _
  have hn : length h (ℓ-z) = 2*m-1 := by
    rw [length,hh,hr,← pow_add,Nat.add_sub_of_le hz,hm]
  have hc : capacity h (ℓ-z) a = K := by rw [capacity,hn]
  have hw : largest (ℓ-z) a = 3*w := by unfold largest w B; ring
  have hj := s.jobs
  rw [hn] at hj
  have ht := s.time
  have hp := s.peak
  have hf := s.full
  have fit := s.fits
  rw [hc] at hp hf fit
  refine ⟨by omega,?_,hp,hf,hw ▸ s.max,hw ▸ s.attains hpos,s.uniform,fit,?_⟩
  · have : 0 < 3^ℓ := Nat.pow_pos (by decide)
    omega
  · exact b.P.addresses (show 0 < 7*a by omega) s.uniform (s.terminals.trans hn) s.grid fit

end DSA.Hardness.Prefix
