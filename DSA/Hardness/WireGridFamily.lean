/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireGridDimensions

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM


namespace GridProgram

/-- The extra constant-load promise applies to the padded list.
The original list has a linear number of requests. -/
def Family (full : Bool) (x : Query) :=
  (if full then Fill.Valid x else Valid x ∧
    20*x.2.2.length ≤ x.2.1 ∧ x.2.1 ≤ 60*x.2.2.length ∧
    ∀ i, (x.2.2.get i).2.1 ≤ x.2.2.length) ∧
  (palette x.2.2).card ≤ 5*Nat.clog 2 x.2.1 + 7 ∧
  ∀ v ∈ palette x.2.2, v*(Nat.clog 2 x.2.1)^2 ≤ 128*x.2.1

def extend (full : Bool) (K N : ℕ) (s : List Job) : List Job :=
  if full then Wire.fill K N s else s

variable {ι : Type} [Fintype ι] {P : Prefix ι} {K N d : ℕ} {s : List Job}

theorem Dimensions.valid (h : Dimensions P K N) (p : Prints (job P) s)
    (hd : 0 < d) (hk : K ≤ 2^d) (full : Bool) :
    Family full (d,K,extend full K N s) := by
  obtain ⟨w,hw,hm,h₁,h₂⟩ := h.maximum
  have max : ∀ v ∈ P.heights, v ≤ w := by
    intro v hv
    obtain ⟨i,rfl⟩ := Prefix.mem_heights.mp hv
    exact hm i
  have card := h.count
  cases full
  · have size := h.linear
    refine ⟨⟨p.valid h.size hd hk,?_,?_,?_⟩,?_,?_⟩
    · exact (Nat.mul_le_mul_left 20 p.length_eq.le).trans size.1
    · exact size.2.trans_eq (congrArg (60*·) p.length_eq.symm)
    · change ∀ i : Fin s.length, (s.get i).2.1 ≤ s.length
      intro i
      obtain ⟨e,he⟩ := p.index
      rw [he]
      exact ((P.endBy (e i)).trans (h.stop.le.trans h.slots)).trans_eq p.length_eq.symm
    · change (palette s).card ≤ 5*Nat.clog 2 K + 7
      rw [p.palette]
      omega
    · intro v hv
      have hh := max v (p.palette ▸ (show v ∈ palette s from hv))
      exact (Nat.mul_le_mul_right _ hh).trans h₂
  · have eq := h.stop
    subst N
    have hh := p.fill_palette K
    have valid := Fill.valid_of_prints p h.size hd hk (by omega)
      (fun a ha => (Nat.mul_le_mul_right _ (max a ha)).trans h₁)
    refine ⟨valid,?_,?_⟩
    · change (palette (Wire.fill K (P.T+1) s)).card ≤ 5*Nat.clog 2 K + 7
      exact (Finset.card_le_card hh).trans ((Finset.card_insert_le _ _).trans (by omega))
    · intro v hv
      have vbound : v ≤ w := (Finset.mem_insert.mp (hh hv)).elim (fun e => e.le.trans hw) (max _)
      exact (Nat.mul_le_mul_right _ vbound).trans h₂

theorem Dimensions.same (h : Dimensions P K N) (p : Prints (job P) s)
    (full : Bool) (ho : Proper s) :
    ∃ hp : Proper (extend full K N s), ∀ H, (read _ hp).Feasible H ↔ (read s ho).Feasible H := by
  have eq := h.stop
  subst N
  cases full
  · exact ⟨ho,fun _ => Iff.rfl⟩
  · exact ⟨(p.fill K).proper,fun H =>
      (p.fill_feasible h.size.peak _ H).trans (p.feasible ho H).symm⟩

end GridProgram
end DSA.Hardness.Wire
