/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMRestoreTerm

@[expose] public section

namespace DSA.RAM.Peak.Restore
open Exact Exact.Term Block Machine.SweepTape
open scoped DSA.RAM.Block

variable {n B p D i : ℕ} {A : Projection n} {m : Mem} {c : OffsetCode p D A}
    {y : Fin A.m → ℕ}

def init := set (.lit 12) q ▷ Order.multiply 13 12 1 40 ▷ set (.lit 2) jobs
def setupCost := 1 + (Order.multCost 40 + 1)

theorem setup (v : Room c y B) (s : Mem) :
    ∃ t, Runs B (data c y) init s t setupCost ∧ Config D t ∧ t 2 = n := by
  let u := write s 12 (reciprocal D)
  have he : u 12 = reciprocal D := write_eq ..
  have ha := (q_term (m := s) (c := c) (y := y)).assign 12 v.reciprocal
  obtain ⟨t,ht,hu,hf⟩ := Order.multiply_run (data c y) 13 1 40 he (reciprocal_pos v.large)
    (show 1*reciprocal D^40 ≤ B by rw [one_mul];exact v.power)
    (by have := v.large;have := v.degree;omega)
  have hb := (jobs_term (m := t) (c := c) (y := y)).assign 2 v.jobs
  rw [one_mul] at hu
  refine ⟨_,ha.seq (ht.seq hb),⟨?_,?_⟩,write_eq ..⟩
  · rw [write_ne (by decide),hf _ (by decide) (by decide),he]
  · rw [write_ne (by decide),hu]

structure Ready (c : OffsetCode p D A) (y : Fin A.m → ℕ) (i : ℕ) (m : Mem) : Prop where
  config : Config D m
  jobs : m 2 = n
  current : m 7 = i
  written : ∀ j : Fin n, j.val < i → m (bottom (j.val+1)) = c.read y j

def saveOne := Order.storeAt bottomAt
def restore := scan 7 jobs saveOne
def restoreCost (n : ℕ) := 1+(n*(1+1+1)+1)

theorem ready_next (v : Room c y B) (h : Ready c y i m) (hi : i < n) :
    ∃ t, Runs B (data c y) saveOne m t 1 ∧ t 7 = i ∧ Ready c y (i+1) (write t 7 (i+1)) := by
  have hh := Order.write_value h.current (bottom_term (c := c) (y := y) h.current hi h.config v.large)
    (v.result ⟨i,hi⟩) (w := 1)
  refine ⟨_,hh,(write_ne (by unfold bottom;omega) _ _).trans h.current,
    ⟨?_,?_⟩,?_,write_eq ..,?_⟩
  · rw [write_ne (by decide),write_ne (by unfold bottom;omega),h.config.1]
  · rw [write_ne (by decide),write_ne (by unfold bottom;omega),h.config.2]
  · rw [write_ne (by decide),write_ne (by unfold bottom;omega),h.jobs]
  intro j hj
  rw [write_ne (by unfold bottom;omega)]
  by_cases hji : j.val = i
  · subst i;rw [write_eq]
  rw [write_ne (by unfold bottom;omega),h.written _ (by omega)]

theorem restore_run (v : Room c y B) (s : Mem) :
    ∃ t, Runs B (data c y) (init ▷ restore) s t (setupCost+restoreCost n) ∧
      Holds (c.read y) t ∧ t 2 = n := by
  obtain ⟨m,hm,ha,hb⟩ := setup v s
  have h₀ : Ready c y 0 (write m 7 0) :=
    ⟨by simpa [Config,write] using ha,(write_ne (by decide) _ _).trans hb,write_eq ..,
      fun _ h => (Nat.not_lt_zero _ h).elim⟩
  obtain ⟨t,ht,hh⟩ := scanning (b := jobs) (Ready c y) (fun _ _ _ a => ⟨a.current,jobs_term⟩)
    v.jobs (fun _ hi _ h => ready_next v h hi) h₀
  exact ⟨_,hm.seq ht,fun i => hh.written _ i.isLt,hh.jobs⟩

def decoder := (init ▷ restore) ▷ writeAll
def cost (n : ℕ) := setupCost + restoreCost n + printCost n
def fuel (n B : ℕ) := timeBound decoder (cost n * tick B)

theorem run (v : Room c y B) :
    let s := runFor decoder.program (input c y) (fuel n B)
    s.status = .halted ∧ s.time ≤ fuel n B ∧ result s = output (c.read y) := by
  obtain ⟨m,hm,hy,hn⟩ := restore_run v Order.blank
  obtain ⟨r,h₁,h₂,h₃,h₄⟩ := hm v.valid (fun _ => Nat.zero_le _) {} (fun _ => rfl)
  obtain ⟨z,h₅,h₆⟩ := print_run v.valid h₄ h₃ h₂ hy hn
  have h₇ : Exec (input c y) decoder {} z (cost n * tick B) := by
    rw [cost,add_mul]
    exact h₁.seq h₅
  obtain ⟨halt,heq,hcost⟩ := executes h₇
  exact ⟨halt,hcost,heq.trans h₆⟩

theorem cost_bound (n : ℕ) : cost n ≤ 160*(n+1) := by
  unfold cost setupCost Order.multCost restoreCost printCost
  omega

def constant := 160*(8*Exact.limit)*penalty decoder.program + 1
def time (n B : ℕ) := constant * (n+1) * (Exact.span B)^3

theorem fuel_bound (n B : ℕ) : fuel n B ≤ time n B := by
  have h := Nat.mul_le_mul_right (penalty decoder.program) (Nat.mul_le_mul_right
    (tick B) (cost_bound n))
  rw [time,constant,add_mul _ 1,add_mul,one_mul,fuel,timeBound]
  apply Nat.add_le_add
  · apply h.trans_eq
    unfold tick Exact.unit
    ring
  exact Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (span_pos B))

theorem uniform (v : Room c y B) {t : ℕ} (ht : time n B ≤ t) :
    let s := runFor decoder.program (input c y) t
    s.status = .halted ∧ s.time ≤ t ∧ result s = output (c.read y) ∧
      ∀ j ≤ t, footprint (runFor decoder.program (input c y) j) ≤ t := by
  obtain ⟨hs,hc,he⟩ := run v
  have hl := (fuel_bound n B).trans ht
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hl
  have ha : runFor decoder.program (input c y) t =
      runFor decoder.program (input c y) (fuel n B) := by
    rw [hj,runFor,run_add]
    exact run_absorbed _ _ (by change (runFor _ _ _).status ≠ _;rw [hs];decide) _
  dsimp only
  rw [ha]
  refine ⟨hs,hc.trans hl,he,?_⟩
  intro j hj
  exact (prefix_space _ _ hj).trans (by rw [ha];exact hc.trans hl)

end DSA.RAM.Peak.Restore
