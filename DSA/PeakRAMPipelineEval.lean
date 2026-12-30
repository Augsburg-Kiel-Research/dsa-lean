/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMPipeline
@[expose] public section

namespace DSA.RAM.Peak.Pipeline
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

/-! Executable semantics. All stages get the same timeout, for observation
only. A halted state is absorbing, so no numerical budget, status or
time is communicated from one stage to the next as advice. -/

variable {n t u w k : ℕ} {I J : Input} {p : Cmd} {b : Program}
    {x y : List ℤ} {ε : ℚ}

structure Report where
  ok : Bool
  values : List ℤ
  time : ℕ
  traffic : ℕ

def runStage (b : Program) (I : Input) (k : ℕ) : Report :=
  let s := runFor b I k
  ⟨match s.status with | .halted => true | _ => false,result s,s.time,inputLength I⟩

theorem run_time (I : Input) (s : State b) (k : ℕ) : s.time ≤ (RAM.run I k s).time := by
  induction k generalizing s with
  | zero => exact le_rfl
  | succ k ih => exact (step_time I s).trans (ih _)

theorem Call.observe (h : Call b I y t) (hk : t ≤ k) :
    runStage b I k = ⟨true,y,t,inputLength I⟩ := by
  obtain ⟨l,hl,rfl,rfl⟩ := h
  have he : runFor b I k = runFor b I l := by
    rcases le_total l k with h|h
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [runFor,run_add]
      exact run_absorbed I (runFor b I l) (by rw [hl];decide) r
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
    have hu : runFor b I (k+r) = RAM.run I r (runFor b I k) := run_add ..
    by_cases hr : (runFor b I k).status = .running
    · have h₀ : k ≤ (runFor b I k).time :=
        (Nat.le_add_left _ _).trans (run_bound I _ _ hr)
      rw [hu] at hk hl
      cases r with
      | zero => exact (show runFor b I k = RAM.run I 0 (runFor b I k) from rfl).trans hu.symm
      | succ r =>
        exact ((h₀.trans_lt ((step_running I _ hr).trans_le (run_time I _ r))).not_ge hk).elim
    rw [hu,run_absorbed _ _ hr]
  dsimp only [runStage]
  rw [he,hl]

structure Prefix where
  ok : Bool
  shared : List ℤ
  data : List ℤ
  time : ℕ
  traffic : ℕ

def prepare (I J : Input) (k : ℕ) : Prefix :=
  let u := runStage Sorting.Padding.program I k
  let s := runStage Sorting.Ranks.program u.values.toArray k
  let r := runStage Scatter.restore s.values.toArray k
  let h := runStage Height.program J k
  let a := runStage Height.prefixCode.program J k
  let f := runStage Order.peakCode.program (compact a.values r.values h.values).toArray k
  let v := runStage Peak.program f.values.toArray k
  ⟨u.ok && s.ok && r.ok && h.ok && a.ok && f.ok && v.ok,h.values.take 1,
    join a.values r.values h.values v.values,
    u.time + (s.time+r.time+h.time+a.time+f.time+v.time),
    u.traffic+s.traffic+r.traffic+h.traffic+a.traffic+f.traffic+v.traffic⟩

theorem input_volume (x : List ℤ) : inputLength x.toArray = volume x := by
  simp [inputLength,volume]

theorem Front.observe (h : Front I J x y t w) (hk : t ≤ k) :
    prepare I J k = ⟨true,x,y,t,w⟩ := by
  cases h with
  | run h₁ h₂ h₃ h₄ h₅ h₆ h₇ _ =>
    simp only [prepare,h₁.observe (k:=k) (by omega),h₂.observe (k:=k) (by omega),
      h₃.observe (k:=k) (by omega),h₄.observe (k:=k) (by omega),h₅.observe (k:=k) (by omega),
      h₆.observe (k:=k) (by omega),h₇.observe (k:=k) (by omega),input_volume]
    congr 1
    omega

def recover (x : List ℤ) (k : ℕ) : Report :=
  let a := runStage Order.peakCode.program (problem x) k
  let b := runStage Peak.peakCode.program a.values.toArray k
  let c := runStage Order.exactCode.program (Order.withParameter (problem x) b.values) k
  let z := runStage Exact.program c.values.toArray k
  let r := runStage Restore.decoder.program (insert x z.values) k
  ⟨a.ok && b.ok && c.ok && z.ok && r.ok,r.values,a.time+b.time+c.time+z.time+r.time,
    a.traffic+b.traffic+c.traffic+z.traffic+r.traffic⟩

theorem Back.observe (h : Back x y t w) (hk : t ≤ k) :
    recover x k = ⟨true,y,t,w⟩ := by
  cases h with
  | run h₁ h₂ h₃ h₄ h₅ _ =>
    simp only [recover,h₁.observe (k:=k) (by omega),h₂.observe (k:=k) (by omega),
      h₃.observe (k:=k) (by omega),h₄.observe (k:=k) (by omega),h₅.observe (k:=k) (by omega),
      input_volume]
    rfl

def evaluate (p : Cmd) (I J : Input) (k : ℕ) : Report :=
  if I.size = 0 then
    let r := runStage empty.program I k
    ⟨r.ok,r.values,r.time,r.traffic+inputLength J+volume r.values⟩
  else
    let a := prepare I J k
    let b := runStage p.program a.data.toArray k
    let c := recover b.values k
    let y := a.shared ++ c.values
    ⟨a.ok && b.ok && c.ok,y,a.time+b.time+c.time,a.traffic+b.traffic+c.traffic+volume y⟩

theorem Run.observe (h : Run p I J y t w) (hk : t ≤ k) :
    evaluate p I J k = ⟨true,y,t,w⟩ := by
  cases h with
  | nil he ha => simp only [evaluate,ite_eq_left he,ha.observe hk]
  | cons he ha hb hc =>
    simp only [evaluate,ite_eq_right he,ha.observe (k:=k) (by omega),
      hb.observe (k:=k) (by omega),hc.observe (k:=k) (by omega),input_volume]
    rfl

theorem machine (hp : Kernel p) (X : Instance (Fin n)) (he : 0 < ε) (h1 : ε ≤ 1) :
    let I := endpoints X
    let J := Height.input X ε
    let T := time (rate p) (inputLength I + inputLength J) ⌈1/ε⌉₊
    let r := evaluate p I J T
    r.ok = true ∧ cost I J r.time r.traffic ≤ T ∧ Answer X ε r.values := by
  obtain ⟨ys,t,w,h,ha,ht⟩ := theorem3 hp X he h1
  have hs := h.observe ((Nat.le_add_right ..).trans ht)
  dsimp only
  rw [show evaluate p (endpoints X) (Height.input X ε)
    (time (rate p) (inputLength (endpoints X)+inputLength (Height.input X ε)) ⌈1/ε⌉₊) = _ from hs]
  exact ⟨rfl,ht,ha⟩

end DSA.RAM.Peak.Pipeline
