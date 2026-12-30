/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMOrderKeys

@[expose] public section

namespace DSA.RAM.Peak.Order
open Exact Exact.Term Block
open scoped DSA.RAM.Block

/-! The two leading words are the number of jobs and a parameter.
The three following vectors are in job-ID order. For the compact
instance they are exactly the two rank vectors and the heights
produced by the height rounding program. -/

variable {n B i : ℕ} {S : Sheet n} {m : Mem}

def Sheet.field (S : Sheet n) (i : ℕ) :=
  if i = 0 then n else if i = 1 then S.p else
  if i < 2*n+2 then S.stamp (i-2)
  else if h : i-(2*n+2) < n then S.h ⟨_,h⟩ else 0

def Sheet.data (S : Sheet n) := Array.ofFn (fun i : Fin (3*n+2) => S.field i.val)
def Sheet.input (S : Sheet n) := encodeInput S.data

theorem Sheet.length (S : Sheet n) : S.data.size = 3*n+2 := by simp [data]

theorem Sheet.load_eq (S : Sheet n) (hi : i < 3*n+2) : load S.data i = S.field i := by
  simp [load,data,hi]

theorem Sheet.input_eq (S : Sheet n) : S.input =
    ((n:ℤ) :: S.p :: ((output S.left ++ output S.right) ++ output S.h)).toArray := by
  apply Array.ext
  · simp [input,encodeInput,data,output];omega
  intro i hi _
  have hx : i < 3*n+2 := by simpa [input,encodeInput,data] using hi
  simp only [input,encodeInput,data,Array.getElem_map,Array.getElem_ofFn,List.getElem_toArray]
  match i with
  | 0 => simp [field]
  | 1 => simp [field]
  | j+2 =>
    simp only [List.getElem_cons_succ,field,show j+2 ≠ 0 by omega,show j+2 ≠ 1 by omega,
      ite_false,Nat.add_sub_cancel]
    by_cases hj : j < 2*n
    · rw [List.getElem_append_left (by simp [output];omega),ite_eq_left (by omega),stamp]
      split
      · rw [List.getElem_append_left (by simp [output];omega)]
        simp [output]
      · rw [List.getElem_append_right (by simp [output];omega),dite_eq_left (by omega)]
        simp [output]
    rw [List.getElem_append_right (by simp [output];omega),ite_eq_right (by omega),
      dite_eq_left (by omega)]
    simp [output,show j+2-(2*n+2) = j-(n+n) by omega]

structure Room (S : Sheet n) (B : ℕ) : Prop where
  jobs : 128+24*n ≤ B
  heights : ∀ i, S.h i ≤ B
  param : S.p ≤ B
  starts : ∀ i, S.left i < 2*n
  stops : ∀ i, S.right i < 2*n

theorem Room.stamp (v : Room S B) (i : ℕ) (hi : i < 2*n) : S.stamp i < 2*n := by
  unfold Sheet.stamp
  split
  · exact v.starts _
  split
  · exact v.stops _
  omega

theorem Room.key (v : Room S B) (i : ℕ) (hi : i < 2*n) : S.key i ≤ 4*n := by
  unfold Sheet.key
  have := v.stamp i hi
  apply (Nat.sub_le _ _).trans
  omega

theorem Room.valid (v : Room S B) : Valid B S.data := by
  intro i
  have := v.jobs
  by_cases hi : i < 3*n+2
  · rw [S.load_eq hi,Sheet.field]
    split
    · omega
    split
    · exact v.param
    split
    · exact (v.stamp (i-2) (by omega)).le.trans (by omega)
    rw [dite_eq_left (by omega)]
    exact v.heights _
  have hh : S.data.size ≤ i := by rw [S.length];omega
  simp [load,Array.getElem?_eq_none hh]

def jobs := E.read (.lit 0)
def param := E.read (.lit 1)
def amount := E.lit 2 * jobs
def address := E.lit 128 + E.lit 24 * jobs
def heightAt (j : E) := E.read (amount + E.lit 2 + j)

theorem jobs_term : Term B S.data m jobs n :=
  (lit 0).read (by rw [S.length];omega) (by rw [S.load_eq (by omega)];simp [Sheet.field])

theorem param_term : Term B S.data m param S.p :=
  (lit 1).read (by rw [S.length];omega) (by rw [S.load_eq (by omega)];simp [Sheet.field])

theorem amount_term : Term B S.data m amount (2*n) := (lit 2).mul jobs_term

theorem address_term : Term B S.data m address (128+24*n) :=
  (lit 128).add ((lit 24).mul jobs_term)

theorem height_term {a : E} (h : Term B S.data m a i) (hi : i < n) :
    Term B S.data m (heightAt a) (S.h ⟨i,hi⟩) := by
  refine ((amount_term.add (lit 2)).add h).read (by rw [S.length];omega) ?_
  rw [S.load_eq (by omega),Sheet.field,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),Nat.add_sub_cancel_left,dite_eq_left hi]

end DSA.RAM.Peak.Order
