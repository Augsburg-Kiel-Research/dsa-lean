/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMRows
public import DSA.ReductionTapeTransfer

@[expose] public section

namespace DSA.RAM.Peak
open Exact

open Block DSA.Parameters
open scoped DSA.RAM.Block

variable {B n D P : ℕ} {e : Events n} {h : Fin n → ℕ} {X : Instance (Fin n)}

def computation := (measure ▷ convertRows) ▷ writeAll
def program := computation.program
def units (D n : ℕ) := measureCost n + convertCost D n + printCost (n+n+1)
def fuel (D n B : ℕ) := timeBound computation (units D n * tick B)

def input (e : Events n) (h : Fin n → ℕ) (D : ℕ) := encodeInput (source e h D)

theorem run (u : e.Sorted X) (v : Limits D B h) (hp : 0 < maximum e h (2*n)) :
    let s := runFor program (input e h D) (fuel D n B)
    s.status = .halted ∧ s.time ≤ fuel D n B ∧
      result s = output (vector D (maximum e h (2*n)) h) := by
  obtain ⟨m,hm,ho⟩ := measure_run u v.room
  obtain ⟨t,ht,hn,hy⟩ := convert_rows (e := e) v hp (v.room.max_bound _ _) ho
  have hh := hm.seq ht
  have hI := v.room.valid e
  obtain ⟨r,hr,hr',hrm,hb⟩ := hh hI (fun _ => Nat.zero_le _) {} (fun _ => rfl)
  obtain ⟨w,hw,heq⟩ := print_run hI hb hrm hr' hy hn
  have hg := hr.seq hw
  have ha : Exec (input e h D) computation {} w (units D n*tick B) := by
    rw [units,add_mul]
    exact hg
  obtain ⟨halt,heq',hf⟩ := executes ha
  exact ⟨halt,hf,heq'.trans heq⟩

variable [Nonempty (Fin n)]

def screened (D : ℕ) (X : Instance (Fin n)) (i : Fin n) :=
  let Z := Reduction.inPeakUnits X
  if Z.height i ≤ tiny D then 0 else Reduction.integerHeight D (Z.height i)

theorem zero_iff (hd : 1024 ≤ D) (i : Fin n) :
    screened D X i = 0 ↔ i ∈ Reduction.small (Reduction.inPeakUnits X) D := by
  have hp := (Reduction.grid D hd).round_pos ((Reduction.inPeakUnits X).height i)
  simp [screened,Reduction.small,Reduction.integerHeight_eq hd,hp.ne']

def response (D : ℕ) (X : Instance (Fin n)) (h : Fin n → ℕ) :=
  (↑⌈X.peak⌉₊:ℤ) :: (List.ofFn (fun i => (h i:ℤ)) ++ List.ofFn (fun i => (screened D X i:ℤ)))

theorem normalized (hi : X.Integral h) (i : Fin n) :
    (Reduction.inPeakUnits X).height i = (h i:ℚ)/⌈X.peak⌉₊ := by
  change X.peak⁻¹ * X.height i = _
  rw [hi,← Reduction.integer_peak hi,div_eq_inv_mul]

theorem solved (u : e.Sorted X) (hi : X.Integral h) (v : Limits D B h) :
    let s := runFor program (input e h D) (fuel D n B)
    s.status = .halted ∧ s.time ≤ fuel D n B ∧ result s = response D X h := by
  have hp : 0 < maximum e h (2*n) := by
    have := X.peak_pos
    rw [peak_eq u hi] at this
    exact_mod_cast this
  obtain ⟨hs,ht,hr⟩ := run u v hp
  refine ⟨hs,ht,?_⟩
  rw [hr,vector_eq,response,peak_eq u hi,Nat.ceil_natCast]
  have he (i : Fin n) : code D (maximum e h (2*n)) (h i) = screened D X i := by
    simp only [code_eq v.large hp,screened,normalized hi,peak_eq u hi,Nat.ceil_natCast]
  simp only [he]

end DSA.RAM.Peak
