/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireAdvice
public import DSA.Hardness.WireTwinWeightFill

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM


namespace Advice

/- The placed list before the extra unit jobs are inserted and
the placed list afterwards. Both are in the canonical piece order. -/
variable {J : Type} [Fintype J] {P : Prefix J} {K c : ℕ} {u : List (Job × ℕ)} {s : List Job}

theorem split_certificates (pk : P.input.peak = K)
    (jobs : u.map Prod.fst = pieces c s)
    (fit : ∃ y, (P.splitAt c).Packed y K ∧
      Prints (fun j => (job (P.splitAt c) j,y j)) u) :
    Certificate K (pieces c s) (u.map Prod.snd) ∧
    Certificate K (pieces c (fill K (P.T+1) s)) (filledBottoms K (P.T+1) u) := by
  obtain ⟨y,hp,pr⟩ := fit
  obtain ⟨z,hz,pz⟩ := fillPlaced_split_correct pr hp
  constructor
  · rw [← jobs]
    exact pr.certificate hp ((P.split_peak c).trans pk)
  · rw [← fillPlaced_split_fst K (P.T+1) c jobs]
    exact pz.certificate hz (((P.fill K).split_peak c).trans (P.fill_peak K pk))

theorem twin_certificates (pk : P.input.peak = K) (hc : 1 ≤ c)
    (jobs : u.map Prod.fst = halves c s)
    (fit : ∃ y, (P.halfUnits c).Packed y (2*K) ∧
      Prints (fun j => (job (P.halfUnits c) j,y j)) u) :
    Certificate (2*K) (halves c s) (u.map Prod.snd) ∧
    Certificate (2*K) (halves c (fill K (P.T+1) s)) (filledBottoms (2*K) (P.T+1) u) := by
  obtain ⟨y,hp,pr⟩ := fit
  obtain ⟨z,hz,pz⟩ := fillPlaced_halves_correct pr hp hc
  constructor
  · rw [← jobs]
    exact pr.certificate hp (by rw [halfUnits_peak,pk]; norm_cast)
  · rw [← fillPlaced_halves_fst K (P.T+1) c jobs hc]
    exact pz.certificate hz (by rw [halfUnits_peak,P.fill_peak K pk]; norm_cast)

end Advice
end DSA.Hardness.Wire
