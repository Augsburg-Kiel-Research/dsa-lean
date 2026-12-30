/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMDispatch

@[expose] public section

/-!
# Cost of the compiled subroutines in a unit-boxing visit

A call records the concrete program, its input, expected output,
and fuel. The sum of the budgets includes the final halt and
all compiler overhead. The calls use separate input tapes.
-/
namespace DSA.RAM.Boxing
open Block Box
open Box.Fast (Visit Plan Invariant split run Node capacity rowCount)
open Strips (width narrow two)
variable {n a W k i b s M R d : ℕ} {l r c : ℕ → ℕ} {X : Instance ℕ}
    {xs ys zs : List ℕ} {ms : List ℚ} {A : Finset ℕ} {v : Visit}

structure Call where
  program : Program
  input : Input
  expected : List ℤ
  fuel : ℕ

def Call.valid (e : Call) :=
  let t := runFor e.program e.input e.fuel
  t.status = .halted ∧ result t = e.expected ∧ t.time ≤ e.fuel

def spent (z : List Call) := (z.map Call.fuel).sum

structure Checked (z : List Call) (t : ℕ) : Prop where
  valid : ∀ e ∈ z, e.valid
  cost : spent z ≤ t

variable {z w : List Call} {e : Call}

theorem Checked.nil (n : ℕ) : Checked [] n :=
  ⟨by simp,by simp [spent]⟩

theorem Checked.one (he : e.valid) (hf : e.fuel ≤ n) : Checked [e] n :=
  ⟨by simpa,by simpa [spent]⟩

theorem Checked.append (hz : Checked z n) (hw : Checked w k) : Checked (z++w) (n+k) := by
  refine ⟨fun e he => (List.mem_append.mp he).elim (hz.valid _) (hw.valid _),?_⟩
  simpa [spent] using Nat.add_le_add hz.cost hw.cost

theorem Checked.weaken (h : Checked z n) (hn : n ≤ k) : Checked z k :=
  ⟨h.valid,h.cost.trans hn⟩

def toll := penalty Marks.program + penalty Dispatch.program + penalty Rows.program +
  penalty Strips.program + penalty Recover.program

def base (W : ℕ) := 512*width W*Recover.logs W
def rate (W : ℕ) := base W*(toll+1)

theorem base_pos (W : ℕ) : 0 < base W :=
  Nat.mul_pos (Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide : 0 < 2) (two W))) (Recover.logs_pos _)

theorem base_le (W : ℕ) : 512*width W ≤ base W :=
  Nat.le_mul_of_pos_right _ (Recover.logs_pos _)

theorem ticket {p : Block 12} (h : n ≤ base W * k) (hk : 0 < k)
    (hp : penalty p.program ≤ toll) : timeBound p n ≤ rate W * k := by
  have hh : n * penalty p.program ≤ base W*k*toll := Nat.mul_le_mul h hp
  have hh' : 1 ≤ base W*k := Nat.mul_pos (base_pos _) hk
  unfold timeBound rate
  rw [mul_right_comm _ (toll+1),Nat.mul_succ]
  omega

theorem scans_le (v : Visit) : v.jobs * (v.marks+1) ≤ v.scans := by
  have hh : v.marks+1 ≤ (v.marks+1)^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  apply Nat.mul_le_mul_left
  omega

theorem scans_pos (hv : v.Good R M) : 0 < v.scans :=
  lt_of_lt_of_le (Nat.mul_pos hv.1 (Nat.succ_pos _)) (scans_le v)

theorem find_cost (hv : v.Good R M) :
    Marks.fuel W v.jobs v.old ≤ rate W*v.scans := by
  apply ticket _ (scans_pos hv) (by unfold toll Marks.program; omega)
  apply (Marks.amount_le _ _ _).trans
  have hh : (v.jobs+1)*(v.old+1) ≤ v.scans := by
    have := hv.1
    calc
      _ ≤ (v.jobs * 2)*(v.old+1) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ v.scans := by rw [mul_assoc];apply Nat.mul_le_mul_left;omega
  rw [mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))) hh

theorem dispatch_cost (hv : v.Good R M) :
    Dispatch.fuel W v.jobs v.marks ≤ rate W*v.scans := by
  apply ticket _ (scans_pos hv) (by unfold toll Dispatch.program;omega)
  have := hv.1
  have h₁ : v.jobs+1 ≤ 2*v.jobs := by omega
  have h₂ : (v.jobs+1)*(v.marks+1) ≤ 2*v.scans := by
    exact (Nat.mul_le_mul_right _ h₁).trans (by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (scans_le v))
  have h₃ := Nat.mul_le_mul_right (width W) h₂
  have h₄ := Nat.le_mul_of_pos_right (width W) (scans_pos hv)
  apply le_trans _ (Nat.mul_le_mul_right _ (base_le W))
  unfold Dispatch.amount
  linarith

theorem paint_cost (hv : v.Good R M) (hk : k ≤ v.old) :
    Rows.fuel W k v.residual ≤ rate W*v.scans := by
  apply ticket _ (scans_pos hv) (by unfold toll Rows.program;omega)
  apply (Rows.amount_le hv hk).trans
  apply Nat.mul_le_mul_right
  have := base_le W
  omega

theorem select_cost (h : k ≤ n) :
    Strips.fuel k W ≤ rate W*(n+1) := by
  apply ticket _ (Nat.succ_pos _) (by unfold toll Strips.program;omega)
  apply le_trans _ (Nat.mul_le_mul_right _ (base_le W))
  unfold Strips.tick
  linarith [Nat.mul_le_mul_right (width W) h,Nat.zero_le (width W*n),Nat.zero_le (width W)]

theorem recover_cost (h : k ≤ n) :
    Recover.fuel k W ≤ rate W*(n+1) := by
  apply ticket _ (Nat.succ_pos _) (by unfold toll Recover.program;omega)
  have hh := Nat.mul_le_mul_right (Recover.clock W) (Nat.succ_le_succ h)
  have hh' : 128*width W ≤ (n+1)*Recover.clock W :=
    (Recover.clock_le _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  unfold Recover.clock base at *
  linarith [Nat.zero_le (width W)]

end DSA.RAM.Boxing
