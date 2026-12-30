/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupNominal

@[expose] public section

namespace DSA.RAM.Peak.Init
open Exact Grouping Grouping.Frames Machine.SweepTape
open scoped DSA.RAM.Block

variable {n d B : ℕ} [Nonempty (Fin n)] {X : Instance (Fin n)} {m t : Mem} {hd : 0 < d}
    {h : Space n d B} {I : Words} {ε : ℚ}

theorem grouping_bound {ι : Type} [Fintype ι] [DecidableEq ι] (C : Config ι B)
    (hh : C.H ≤ B) (hd : C.maxDepth ≤ 2*B.size) :
    stageTime C ≤ 10000*(C.R+1)*(C.N+1)*(B.size+1)^2 := by
  have hh' := Nat.size_le_size hh
  have hu := Nat.size_le_size C.cap
  have hp : Frames.price C ≤ 500*(C.R+1)*(B.size+1) := by
    unfold Frames.price Config.rate
    nlinarith [Nat.zero_le (C.R*B.size)]
  have he : (3*C.maxDepth+2)*(2*C.N)+2 ≤ 14*(C.N+1)*(B.size+1) := by
    nlinarith [Nat.mul_le_mul_right C.N hd]
  have h₁ := Nat.mul_le_mul hp he
  have h₂ : (C.N+1) ≤ (C.R+1)*(C.N+1)*(B.size+1)^2 :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos C.R)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  rw [show 500*(C.R+1)*(B.size+1)*(14*(C.N+1)*(B.size+1)) =
    7000*((C.R+1)*(C.N+1)*(B.size+1)^2) by ring] at h₁
  rw [show 10000*(C.R+1)*(C.N+1)*(B.size+1)^2 =
    10000*((C.R+1)*(C.N+1)*(B.size+1)^2) by ring]
  unfold stageTime Frames.total
  omega

theorem stage_bound (X : Instance (Fin n)) (hd : 0 < d) (h : Space n d B) :
    stageTime (config X hd h) ≤ 10000*(rows d+1)*(n+1)*(B.size+1)^2 :=
  grouping_bound (config X hd h) h.horizon (Nat.mul_le_mul_left 2 (Nat.size_le_size h.jobs))

variable {F : Roster (config X hd h)}

theorem solve_packed (he : 0 < ε) (h1 : ε ≤ 1) (hd' : 1/ε ≤ d)
    (p : Post X hd h m) (ha : Stable n m t) (u : Packed F t) (I : Words) :
    ∃ (A : Machine.SweepTape.Projection n) (c : Restore.Encoding X d A), ∃ v ys,
      Nominal.Emits B I Nominal.assemble t v ys (Nominal.cost n A.m) ∧
      Nominal.cost n A.m ≤ 100*(n+1) ∧ Nominal.Finished X ε hd A c B ys := by
  obtain ⟨l,f,e,hc⟩ := catalogue u
  obtain ⟨v,ys,hv,ht,hf⟩ := Nominal.solve I he h1 hd' (compressed F)
    (persist p.persistent ha) hc (unit_pos n) u.bound h.jobs h.integer
  exact ⟨_,_,v,ys,hv,ht,hf⟩

end DSA.RAM.Peak.Init
