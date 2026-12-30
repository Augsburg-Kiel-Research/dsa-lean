/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupService
public import DSA.PeakRAMPipelineSpec
public import DSA.GroupNominalTime

@[expose] public section

namespace DSA.RAM.Peak.Pipeline
open Exact Grouping Grouping.Frames
open scoped DSA.RAM.Block
variable {n d B k u x y r : ℕ} {m t : Mem} {X : Instance (Fin n)} {c : Cmd}


set_option exponentiation.threshold 10000

theorem plenty (n : ℕ) (hd : 0 < d) : 256 ≤ basePtr n (Init.rows d) := by
  have hh : 1 ≤ (Init.q d)^18 := Nat.one_le_pow _ _ (Init.positive hd)
  unfold basePtr loc Grouping.slots Init.rows
  omega

theorem reciprocal (d : ℕ) : Init.q d = ⌈(Restore.tolerance d)⁻¹⌉₊ := by
  change Init.q d = ⌈(1/(Init.q d:ℚ))⁻¹⌉₊
  simp

variable [Nonempty (Fin n)] {hd : 0 < d} {h : Init.Space n d B}
    {F : Roster (Init.config X hd h)}

theorem suitable (hs : Staged F m) (hb : B = Init.bound n d) :
    Bridge.Suitable (F.data (m 5) hs.space) (Init.q d) := by
  let C := Init.config X hd h
  obtain ⟨f,hf⟩ := F.trace
  refine ⟨⟨plenty n hd,?_⟩,C.small.small,reciprocal d,fun i _ => C.small.tiny i,
    fun a t => Box.Auxiliary.individual_load hf a t⟩
  let v := basePtr n (Init.rows d) + Init.factor X d + n + Init.q d + Init.horizon n + 2
  have hp : 0 < v := by unfold v;omega
  have hv : v^10000 ≤ B := Init.polynomial X hd hb.ge
  change (v^1024)^8 ≤ B
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right hp (by decide : 1024*8 ≤ 10000)).trans hv

end DSA.RAM.Peak.Pipeline
