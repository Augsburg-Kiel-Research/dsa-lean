/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Checkpoints
public import DSA.Hardness.Embed

@[expose] public section

/-!
# Round-UFP and Round-SAP on a uniform path

The edges of the path are the slots of a prefix. A request occupies one
copy of its entire subpath. The capacity constraint in Round-UFP is a
load bound on each edge. In Round-SAP each request also needs a fixed
interval of addresses throughout its subpath.
-/

namespace DSA.Hardness.Prefix
open Finset

variable {I : Type} (S : Prefix I) {N w m k U q : ℕ}

/-- A layout gives each request its path copy and contiguous interval. -/
def RoundSAP (N w : ℕ) : Prop := Nonempty (S.Layout N w)

/-- Allowing real addresses leaves the optimum unchanged. -/
theorem roundSAP_iff_real : S.RoundSAP N w ↔
    ∃ (f : I → Fin N) (y : I → ℝ), (∀ i, 0 ≤ y i ∧ y i + S.height i ≤ w) ∧
      ∀ i j, i ≠ j → S.input.Meet i j → f i = f j →
        y i + S.height i ≤ y j ∨ y j + S.height j ≤ y i := by
  constructor
  · rintro ⟨L⟩
    refine ⟨L.room, fun i => L.offset i, fun i => ⟨Nat.cast_nonneg _, ?_⟩, ?_⟩
    · dsimp only
      exact_mod_cast L.inside i
    · intro i j ne meet same
      have := L.apart i j ne meet same
      unfold Spacing.Separate at this
      dsimp only
      exact_mod_cast this
  · rintro ⟨f, y, h, sep⟩
    have step (i : I) (z : ℝ) (hz : y i + S.height i ≤ z) :
        ⌊y i⌋₊ + S.height i ≤ ⌊z⌋₊ := by
      rw [← Nat.floor_add_natCast (h i).1]
      exact Nat.floor_mono hz
    refine ⟨⟨f, fun i => ⌊y i⌋₊, fun i => ?_, fun i j ne meet same =>
      (sep i j ne meet same).imp (step i _) (step j _)⟩⟩
    simpa using step i _ (h i).2

variable [Fintype I]

def bucket (f : I → Fin N) (r : Fin N) : Finset I := univ.filter (fun i => f i = r)

def Assigned (f : I → Fin N) (w : ℕ) : Prop :=
  ∀ r t, (∑ i ∈ S.present (bucket f r) t, S.height i) ≤ w

def RoundUFP (N w : ℕ) : Prop := ∃ f : I → Fin N, S.Assigned f w

theorem partition_copies (f : I → Fin N) (t : ℕ) (v : I → ℕ) :
    (∑ r, ∑ i ∈ S.present (bucket f r) t, v i) = ∑ i ∈ S.input.live t, v i := by
  classical
  have eq (r : Fin N) : S.present (bucket f r) t =
      (S.input.live t).filter (fun i => f i = r) := by
    ext i
    simp [bucket]
  simp only [eq, sum_filter]
  rw [sum_comm]
  simp

variable {S}

theorem RoundSAP.ufp (h : S.RoundSAP N w) : S.RoundUFP N w := by
  classical
  obtain ⟨L⟩ := h
  refine ⟨L.room, ?_⟩
  intro r t
  let jobs := S.present (bucket L.room r) t
  let cells (i : I) := Ico (L.offset i) (L.offset i + S.height i)
  have hd : (↑jobs : Set I).PairwiseDisjoint cells := by
    intro i hi j hj ne
    obtain ⟨ai, ri⟩ := S.mem_present.mp hi
    obtain ⟨aj, rj⟩ := S.mem_present.mp hj
    have meet := S.input.meet_of_active ((S.active_iff i t).mpr ai) ((S.active_iff j t).mpr aj)
    have sep := L.apart i j ne meet ((mem_filter.mp ri).2.trans (mem_filter.mp rj).2.symm)
    unfold Spacing.Separate at sep
    refine disjoint_left.mpr ?_
    intro x hxi hxj
    have := mem_Ico.mp hxi
    have := mem_Ico.mp hxj
    omega
  have sub : jobs.biUnion cells ⊆ range w := by
    intro x hx
    obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hx
    exact mem_range.mpr ((mem_Ico.mp hxi).2.trans_le (L.inside i))
  have := card_le_card sub
  rw [card_biUnion hd, card_range] at this
  simpa [cells, Nat.card_Ico] using this

namespace Checks
variable (c : S.Checks m U k)

include c in
theorem lower_bound (hu : 6 ≤ U) (hf : S.RoundUFP N (4*U)) : m ≤ N := by
  obtain ⟨f,h⟩ := hf
  have le := sum_le_sum (s := univ) (fun r _ => h r (c.first 0))
  rw [S.partition_copies, c.full, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at le
  exact Nat.le_of_mul_le_mul_right le (by omega)

private def loss {k N : ℕ} (a : Fin k → Fin N → ℕ) (u : ℕ) (r : Fin N) : ℕ :=
  ∑ t, (u - a t r)

private theorem loss_eq {a : Fin k → Fin N → ℕ} {u : ℕ}
    (cap : ∀ t r, a t r ≤ u) (total : ∀ t, ∑ r, a t r = m*u) :
    (∑ r, loss a u r) = k*((N-m)*u) := by
  unfold loss
  rw [sum_comm]
  have eq (t : Fin k) : (∑ r, (u - a t r)) = (N-m)*u := by
    have h : (∑ r, a t r) + (∑ r, (u - a t r)) = N*u := by
      rw [← sum_add_distrib, sum_const_nat (m := u) (fun r _ => Nat.add_sub_of_le (cap t r)),
        card_univ, Fintype.card_fin]
    rw [total] at h
    rw [Nat.sub_mul]
    omega
  rw [sum_const_nat (m := (N-m)*u) (fun t _ => eq t), card_univ, Fintype.card_fin]

private theorem loss_zero {a : Fin k → Fin N → ℕ} {u : ℕ} {r : Fin N}
    (cap : ∀ t r, a t r ≤ u) (hz : loss a u r = 0) (t : Fin k) : a t r = u := by
  have h : u - a t r ≤ loss a u r :=
    single_le_sum (f := fun t => u - a t r) (fun _ _ => Nat.zero_le _) (mem_univ t)
  have := cap t r
  omega

/-- All but at most one copy per missing unit or missing request are regular. -/
theorem regular_copies (hu : 6 ≤ U) {f : I → Fin N} (h : S.Assigned f (4*U)) :
    ∃ A : Finset (Fin N), N ≤ A.card + (16*U + 4*k)*(N-m) ∧
      c.Regular (fun r : ↥A => bucket f r.val) := by
  let v (t : Fin 4) (r : Fin N) := ∑ i ∈ S.present (bucket f r) (c.first t), S.height i
  let w (t : Fin k) (r : Fin N) := (S.present (bucket f r) (c.later t)).card
  have vc (t r) : v t r ≤ 4*U := h r _
  have vs (t) : ∑ r, v t r = m*(4*U) := by
    unfold v
    rw [S.partition_copies, c.full]
  have wc (t r) : w t r ≤ 4 := by
    have lo := sum_le_sum (s := S.present (bucket f r) (c.later t)) (fun i _ => c.lower i)
    rw [sum_const, smul_eq_mul] at lo
    have le : w t r * (U-1) ≤ 4*U := lo.trans (h r _)
    by_contra! h5
    have := (Nat.mul_le_mul_right (U-1) (show 5 ≤ w t r by omega)).trans le
    omega
  have ws (t) : ∑ r, w t r = m*4 := by
    simpa [w, c.count, Nat.mul_comm] using S.partition_copies f (c.later t) (fun _ => 1)
  let p (r : Fin N) := loss v (4*U) r + loss w 4 r
  let A := univ.filter (fun r => p r = 0)
  have bad : (univ.filter (fun r => ¬ p r = 0)).card ≤ ∑ r, p r := by
    rw [card_eq_sum_ones, sum_filter]
    refine sum_le_sum ?_
    intro r _
    split <;> omega
  have eq : (∑ r, p r) = (16*U + 4*k)*(N-m) := by
    unfold p
    rw [sum_add_distrib, loss_eq vc vs, loss_eq wc ws]
    ring
  rw [eq] at bad
  have part := card_filter_add_card_filter_not (s := univ) (fun r => p r = 0)
  rw [card_univ, Fintype.card_fin] at part
  refine ⟨A, part.symm.le.trans (Nat.add_le_add_left bad _), ?_, fun r => h r.val, ?_, ?_⟩
  · intro r s ne
    refine disjoint_left.mpr ?_
    intro i hi hj
    exact ne (Subtype.ext ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))
  · intro r
    exact loss_zero vc (Nat.add_eq_zero_iff.mp (mem_filter.mp r.property).2).1
  · intro r
    exact loss_zero wc (Nat.add_eq_zero_iff.mp (mem_filter.mp r.property).2).2

/-- An assignment into N copies yields a matching. Counting all N copies
before discarding irregular ones saves one unit in the coefficient. -/
theorem decode {v : Fin 3 → Fin m → Fin q} (read : c.Reads v) (hu : 6 ≤ U)
    (hf : S.RoundUFP N (4*U)) :
    m ≤ N ∧ ∃ M : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑M) ∧
      q - M.card ≤ (16*U + 4*k - 1)*(N-m) := by
  have le := c.lower_bound hu hf
  obtain ⟨f,h⟩ := hf
  obtain ⟨A,ha,reg⟩ := c.regular_copies hu h
  obtain ⟨size,M,inj,card⟩ := read _ reg
  rw [Fintype.card_coe] at size card
  refine ⟨le,M,inj,?_⟩
  rw [Nat.sub_mul, Nat.one_mul]
  omega

end Checks
end DSA.Hardness.Prefix
