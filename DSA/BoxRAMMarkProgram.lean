/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMMedian

@[expose] public section

/-!
# Compiled mark-discovery program

The initial tape consists of a count and two consecutive lists
of endpoint pairs. The first list is in arrival order. The second
lists the inherited residuals. The returned words give the progress
mark followed by the two flags for each inherited record.
-/
namespace DSA.RAM.Marks
open Block
open Strips (width narrow two)
open Recover (Store Cmd Reg Base get got get_spec)
open scoped DSA.RAM.Block
variable {n a e j W u k : ℕ} {l r : ℕ → ℕ} {X : Instance ℕ}
    {xs ys zs : List ℕ} {I : Input} {s t : Store}

def main := Recover.start ▷ middle ▷ jump ▷ outer
def program := main.program
def amount (W n y : ℕ) :=
  16*width W + ((24*width W + 3*width W*Recover.logs W) +
    (12*width W + (y+1)*rowCost W n))

def fuel (W n y : ℕ) := timeBound main (amount W n y)

theorem left_stream (l r : ℕ → ℕ) (xs ys : List ℕ) :
    Strips.Stream (tape l r xs ys) 1 (pairs l r xs) := by
  simpa [tape] using Strips.stream_aux [(xs.length:ℤ)]
    ((pairs l r ys).map Int.ofNat) (pairs l r xs)

theorem right_stream (l r : ℕ → ℕ) (xs ys : List ℕ) :
    Strips.Stream (tape l r xs ys) (1+2*xs.length) (pairs l r ys) := by
  simpa [tape,pairs_length,add_comm 1] using Strips.stream_aux
    ((xs.length:ℤ)::(pairs l r xs).map Int.ofNat) [] (pairs l r ys)

theorem raw_spec (hx : short l r W xs) (hy : short l r W ys)
    (hn : 0 < xs.length) (hi : 1+2*xs.length+2*ys.length ≤ W) :
    ∃ t, Exec (tape l r xs ys) main {} t (amount W xs.length ys.length) ∧
      t.out.reverse = (starts l xs:ℤ)::report l r xs ys := by
  let I := tape l r xs ys
  have he : I.size = 1+2*xs.length+2*ys.length := tape_size _ _ _ _
  have ha := he.le.trans hi
  have hs : 1+2*xs.length ≤ I.size := by omega
  have hm : xs.length/2 < xs.length := by omega
  have hk : 1+2*(xs.length/2) < I.size := by omega
  obtain ⟨s,h₁,h,ho⟩ := Recover.start_spec (I:=I) (b:=xs.length)
    (by omega) rfl ha (by omega)
  obtain ⟨t,h₂,ht,ho'⟩ := middle_spec h.toBase hn hs ha hk (tape_start l r ys hm)
    (hx _ (List.getElem_mem hm)).1
  obtain ⟨v,h₃,hv,ho''⟩ := jump_spec ht hs ha
  obtain ⟨w,h₄,hw⟩ := outer_spec hv ha hs he.symm hx hy rfl (right_stream _ _ _ _) (left_stream _ _ _ _)
  refine ⟨w,(h₁.seq (h₂.seq (h₃.seq h₄))),?_⟩
  rw [starts,dite_eq_left hm]
  rw [hw,ho'',ho',ho,List.reverse_append,List.reverse_reverse]
  simp

theorem program_spec (hx : short l r W xs) (hy : short l r W ys)
    (hn : 0 < xs.length) (hi : 1+2*xs.length+2*ys.length ≤ W) :
    let u := runFor program (tape l r xs ys) (fuel W xs.length ys.length)
    u.status = .halted ∧ result u = (starts l xs:ℤ)::report l r xs ys ∧
      u.time ≤ fuel W xs.length ys.length := by
  obtain ⟨v,hv,he⟩ := raw_spec hx hy hn hi
  have hh := executes hv
  dsimp only at hh
  rw [he] at hh
  exact hh

def scale (W : ℕ) := 256*width W*Recover.logs W

theorem amount_le (W n y : ℕ) : amount W n y ≤ scale W*(n+1)*(y+1) := by
  have ht := Nat.le_mul_of_pos_right (width W) (Recover.logs_pos W)
  have h₁ := Nat.mul_le_mul_right n ht
  have h₂ := Nat.mul_le_mul_right y ht
  have h₃ := Nat.mul_le_mul_right (n*y) ht
  unfold amount rowCost scale
  linarith [Nat.zero_le (width W * n),Nat.zero_le (width W * y),Nat.zero_le (width W * n * y),
    Nat.zero_le (width W)]

open Box.Fast (Visit capacity plan)

theorem aggregate {xs : List ℕ} (X : Instance ℕ) {b s : ℕ} (hb : 0 < b) (hs : 0 < s)
    (hd : xs.Nodup) (W : ℕ) :
    let vs := (plan X b s xs).visits
    let M := Box.Fast.width b s xs.length
    (vs.map fun v => amount W v.jobs v.old).sum ≤
      scale W*(M+1)*(2*(xs.length.size*xs.length)) := by
  let M := Box.Fast.width b s xs.length
  have hp := (Box.Fast.locate_spec X hb hs hd).2.2
  suffices hh : ∀ vs : List Visit, (∀ v ∈ vs, v.Good (Box.budget (b*s*s)) M) →
      (vs.map fun v => amount W v.jobs v.old).sum ≤ scale W*(M+1)*(2*Box.Fast.mass vs) from
    (hh _ hp.good).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp.work))
  intro vs
  induction vs with
  | nil => simp [Box.Fast.mass]
  | cons v vs ih =>
    intro h
    obtain ⟨hj,ho,_⟩ := h v List.mem_cons_self
    have hu : amount W v.jobs v.old ≤ scale W*(M+1)*(2*v.jobs) := by
      apply (amount_le _ _ _).trans
      rw [mul_right_comm]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    rw [List.map_cons,List.sum_cons,show Box.Fast.mass (v::vs) = v.jobs+Box.Fast.mass vs from rfl,
      mul_add 2,mul_add]
    exact Nat.add_le_add hu (ih fun t ht => h t (List.mem_cons_of_mem _ ht))

end DSA.RAM.Marks
