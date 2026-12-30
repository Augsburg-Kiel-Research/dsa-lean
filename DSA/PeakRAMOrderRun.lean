/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMOrderGenerate
public import DSA.PeakRAMOrderPairs
@[expose] public section

namespace DSA.RAM.Peak.Order
open Exact Exact.Term Block
open scoped DSA.RAM.Block

variable {n B D N w t : ℕ} {S : Sheet n} {g c : Cmd} {x : E}
    {X : Instance (Fin n)} {O : Events n → Input}

def pipeline (g : Cmd) (x : E) (c : Cmd) := ((g ▷ sort) ▷ prepare x c) ▷ writeAll
def cost (n D N w : ℕ) := (paramCost D + sortCost n) + prepCost N w + printCost N
def exactCode := pipeline .skip (amount * E.lit 3 + E.lit 3) triples
def peakCode := pipeline params (E.lit 5 * jobs + E.lit 5) pairs

def Returns (p : Program) (S : Sheet n) (X : Instance (Fin n)) (O : Events n → Input) (t : ℕ) :=
  let u := runFor p S.input t
  u.status = .halted ∧ u.time ≤ t ∧
  (∀ i ≤ t, footprint (runFor p S.input i) ≤ t) ∧
  ∃ e : Events n, e.Sorted X ∧ (result u).toArray = O e

theorem drive {y : Events n → Fin N → ℕ} (v : Room S B) (hs : S.respective X)
    (hg : Generated B S g D) (hx : ∀ m, Term B S.data m x N)
    (hn : N ≤ 6*n+5) (hy : ∀ e, Bounded (target D) B → Fills B S e (target D) (y e) c w)
    (ho : ∀ e, (output (y e)).toArray = O e)
    (ht : timeBound (pipeline g x c) (cost n D N w * tick B) ≤ t)
    (hf : Fit x := by decide) : Returns (pipeline g x c).program S X O t := by
  obtain ⟨s,hz,ha,hb⟩ := hg
  obtain ⟨m,e,hm,he,hu,hr⟩ := sort_run v hs s
  obtain ⟨u,hw,hy',hn'⟩ := prepare_run (hy e hb) hu (config_after ha hr) (hx m) hn
    (by have := v.jobs;omega) hf
  have hh := (hz.seq hm).seq hw
  obtain ⟨r,h₁,h₂,h₃,h₄⟩ := hh v.valid (fun _ => Nat.zero_le _) {} (fun _ => rfl)
  obtain ⟨z,h₅,h₆⟩ := print_run v.valid h₄ h₃ h₂ hy' hn'
  have h₇ : Exec S.input (pipeline g x c) {} z (cost n D N w * tick B) := by
    rw [cost,add_mul]
    exact h₁.seq h₅
  obtain ⟨halt,heq,hcost⟩ := executes h₇
  let p := (pipeline g x c).program
  let f := timeBound (pipeline g x c) (cost n D N w * tick B)
  have heq' : runFor p S.input t = runFor p S.input f := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le ht
    rw [hj,runFor,run_add]
    exact run_absorbed _ _ (by change (runFor p S.input f).status ≠ _;exact halt ▸ by decide) _
  unfold Returns
  dsimp only
  rw [heq']
  refine ⟨halt,hcost.trans ht,?_,e,he,?_⟩
  · intro i hi
    exact (prefix_space _ _ hi).trans (by rw [heq'];exact hcost.trans ht)
  rw [heq,h₆,ho]

theorem exact_run (v : Room S B) (hs : S.respective X)
    (ht : timeBound exactCode (cost n 0 (2*n*3+3) 6 * tick B) ≤ t) :
    Returns exactCode.program S X (fun e => Exact.input e S.h S.p) t := by
  exact drive v hs (skipped B S) (fun _ => (amount_term.mul (lit 3)).add (lit 3))
    (by omega) (fun _ _ => triples_fill v) (exact_result S) ht

theorem peak_run (v : Room S B) (hs : S.respective X) (hp : precision S.p = D)
    (hb : 2^(D^6) ≤ B) (ht : timeBound peakCode (cost n D (5*n+5) 8 * tick B) ≤ t) :
    Returns peakCode.program S X (fun e => encodeInput (data e S.h (target D))) t := by
  exact drive v hs (generated hp hb) (fun _ => ((lit 5).mul jobs_term).add (lit 5))
    (by omega) (fun _ ha => pairs_fill v ha) (fun e => peak_result S e (target D)) ht

theorem cost_bound (hn : N ≤ 6*n+5) (hw : w ≤ 8) :
    cost n D N w ≤ 2500 * (D+1) * (n+1) * (n.size+1) := by
  have hh := param_cost D
  have hs := sort_cost n
  have hv := Nat.mul_le_mul hn (show w+1+1 ≤ 10 by omega)
  unfold cost prepCost printCost
  nlinarith [Nat.zero_le (D*n*n.size)]

end DSA.RAM.Peak.Order
