/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.TwoCompilePeak
public import DSA.Hardness.Rounds

@[expose] public section

/-!
# Counting full copies with demands three and four

The unused capacity over all copies in a full checkpoint is 14(N−m).
A copy with c requests accounts for at least 4−c units of this slack,
plus one more if its load is below 14. There are exactly 4m requests,
so only 10(N−m) copies can fail the test.
-/

namespace DSA.Hardness.Two
open Finset
open Prefix (bucket)

section
variable {I : Type} [Fintype I] (S : Prefix I) {m N : ℕ} (f : I → Fin N)

private noncomputable def deficient (t : ℕ) :=
  univ.filter (fun r => (∑ i ∈ S.present (bucket f r) t, S.height i) ≠ 14)

private theorem deficient_bound (cap : S.Assigned f 14)
    (bounds : ∀ i, 3 ≤ S.height i ∧ S.height i ≤ 4) (t : ℕ)
    (full : (∑ i ∈ S.input.live t, S.height i) = m*14)
    (live : (S.input.live t).card = 4*m) :
    (deficient S f t).card ≤ 10*(N-m) := by
  let c (r : Fin N) := (S.present (bucket f r) t).card
  let w (r : Fin N) := ∑ i ∈ S.present (bucket f r) t, S.height i
  have eq (r : Fin N) : w r + (if w r ≠ 14 then 1 else 0) ≤ 10+c r := by
    have low : c r * 3 ≤ w r := by
      simpa [c,w] using sum_le_sum (s := S.present (bucket f r) t) (fun i _ => (bounds i).1)
    have high : w r ≤ c r * 4 := by
      simpa [c,w] using sum_le_sum (s := S.present (bucket f r) t) (fun i _ => (bounds i).2)
    have : w r ≤ 14 := cap r t
    split <;> omega
  have hc : ∑ r, c r = 4*m := by
    simpa [c,live] using S.partition_copies f t (fun _ => 1)
  have hw : ∑ r, w r = m*14 := (S.partition_copies f t S.height).trans full
  have he : (∑ r, if w r ≠ 14 then 1 else 0) = (deficient S f t).card := by
    rw [deficient,card_eq_sum_ones,sum_filter]
  have h := sum_le_sum (s := univ) (fun r _ => eq r)
  rw [sum_add_distrib,sum_add_distrib,hc,hw,he,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul] at h
  omega

end

variable {m q N L : ℕ} {v W : Fin 3 → Fin m → Fin q}

def copies (v W : Fin 3 → Fin m → Fin q) (L : ℕ) (hm : 0 < m) :=
  compile (steps (program v W L)) q 3 hm (by decide)

theorem copies_demands (hm : 0 < m) (i : (copies v W L hm).Job) :
    (copies v W L hm).tape.height i ∈ ({3,4} : Finset ℕ) := by
  have := compile_bounds (program v W L) q 3 hm (by decide) i
  simp only [copies, mem_insert, mem_singleton]
  omega

theorem copies_lower (hm : 0 < m) (hf : (copies v W L hm).tape.RoundUFP N 14) : m ≤ N := by
  let C := copies v W L hm
  obtain ⟨f,cap⟩ := hf
  have le := sum_le_sum (s := univ) (fun r _ => cap r (C.checkpoint 0))
  have start : (∑ a, ∑ x, C.tape.height (C.current 0 a x)) = m*(∑ a, SwapTable.height 3 0 a) :=
    initial_mass (steps (program v W L)) q 3 hm (by decide) (n := 0) (by decide)
  rw [C.tape.partition_copies, C.live_sum 0 (Nat.zero_le _), start,
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at le
  have eq : (∑ a, SwapTable.height 3 0 a) = 14 := SwapTable.full 3 0
  rw [eq] at le
  omega

theorem copies_regular (hm : 0 < m) (hw : Lists v W)
    {f : (copies v W L hm).Job → Fin N} (cap : (copies v W L hm).tape.Assigned f 14) :
    let C := copies v W L hm
    ∃ A : Finset (Fin N), N ≤ A.card + (420*L+110)*(N-m) ∧
      ∀ r ∈ A, ∀ n, n ≤ C.last → n%2 = 0 →
        (∑ i ∈ C.tape.present (bucket f r) (C.checkpoint n), C.tape.height i) = 14 := by
  intro C
  have endpt : C.last + 1 = 84*L+21 := program_checkpoints v W L 3 hm (by decide)
  let bad (j : ℕ) := deficient C.tape f (C.checkpoint (2*j))
  let B := (range (42*L+11)).biUnion bad
  have small (j : ℕ) (hj : j ∈ range (42*L+11)) : (bad j).card ≤ 10*(N-m) := by
    have hn : 2*j ≤ C.last := by have := mem_range.mp hj; omega
    exact deficient_bound C.tape f cap (compile_bounds _ q 3 hm (by decide)) _
      (program_full hw L hm (by decide : 3 ≤ 3) _ hn (by omega))
      (C.live_card _ hn)
  have upper : B.card ≤ (420*L+110)*(N-m) := by
    refine card_biUnion_le.trans ((sum_le_sum small).trans_eq ?_)
    rw [sum_const,card_range,smul_eq_mul]
    ring
  refine ⟨univ \ B, ?_, ?_⟩
  · rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  · intro r hr n hn even
    obtain ⟨j,rfl⟩ : ∃ j, n = 2*j := ⟨n/2, by omega⟩
    by_contra ne
    exact (mem_sdiff.mp hr).2 (mem_biUnion.mpr
      ⟨j,mem_range.mpr (by omega),mem_filter.mpr ⟨mem_univ _,ne⟩⟩)

end DSA.Hardness.Two
