/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMOrderWrite

@[expose] public section

namespace DSA.RAM.Peak.Order
open Exact Exact.Term Block
open scoped DSA.RAM.Block

variable {n B i k w : ℕ} {S : Sheet n} {m : Mem} {a : Header}
    {e : Events n} {I : Words} {c d : Cmd} {f : Guard} {P : Prop}

theorem use_branch (hg : Checks B I m f P 1) (hp : P) (h : Writes B I m i k c w) :
    Writes B I m i k (f c d) (w+1) := by
  rw [add_comm]
  exact hg.use hp h

theorem skip_branch (hg : Checks B I m f P 1) (hp : ¬P) (h : Writes B I m i k d w) :
    Writes B I m i k (f c d) (w+1) := by
  rw [add_comm]
  exact hg.miss hp h

def tripleIndex := (reg 7 - E.lit 3) / E.lit 3
def tripleID := jobAt tripleIndex + E.lit 1
def tripleMod := reg 7 % E.lit 3

def triples :=
  branch .equal (reg 7) (.lit 0) (storeAt param) <|
  branch .equal (reg 7) (.lit 1) (storeAt amount) <|
  branch .equal (reg 7) (.lit 2) (storeAt jobs) <|
  branch .equal tripleMod (.lit 0) (storeAt (tripleID * ended tripleIndex)) <|
  branch .equal tripleMod (.lit 1) (storeAt (tripleID * begun tripleIndex))
    (storeAt (heightAt (jobAt tripleIndex) * begun tripleIndex))

def exactResult (S : Sheet n) (e : Events n) (i : Fin (2*n*3+3)) :=
  (e.source S.h S.p).field n i.val

theorem exact_result (S : Sheet n) (e : Events n) :
    (output (exactResult S e)).toArray = Exact.input e S.h S.p := by
  apply Array.ext
  · simp [output,Exact.input,encodeInput,Stream.data,Events.source]
  intro i hi _
  simp only [output,Exact.input,encodeInput,Stream.data,exactResult,List.getElem_toArray,
    List.getElem_ofFn,Array.getElem_map,Array.getElem_ofFn,Int.ofNat_eq_natCast]

theorem triples_fill (v : Room S B) : Fills B S e a (exactResult S e) triples 6 := by
  intro i hi m h
  have he := h.current
  have hb := v.jobs
  have hr := register (B := B) (I := S.data) he
  simp only [triples,exactResult,Stream.field,Events.source]
  split
  next hx =>
    apply use_branch (hr.equal (lit 0)) hx
    exact write_value he param_term v.param
  next h₀ =>
    apply skip_branch (hr.equal (lit 0)) h₀
    split
    next hx =>
      apply use_branch (hr.equal (lit 1)) hx
      exact write_value he amount_term (by omega)
    next h₁ =>
      apply skip_branch (hr.equal (lit 1)) h₁
      split
      next hx =>
        apply use_branch (hr.equal (lit 2)) hx
        exact write_value he jobs_term (by omega)
      next h₂ =>
        apply skip_branch (hr.equal (lit 2)) h₂
        have hj : (i-3)/3 < 2*n := by omega
        have ht := (hr.sub (lit 3) (by omega)).div (lit 3) (by decide)
        obtain ⟨hu,hh,hd,ha⟩ := fields h ht hj
        have hm := hr.mod (lit 3) (by decide)
        let y := e ⟨(i-3)/3,hj⟩
        have h₃ : (Events.edit S.h y).1 = (y.1.val+1)*(if y.2 then 0 else 1) := by
          unfold Events.edit;split <;> simp
        have h₄ : (Events.edit S.h y).2.1 = (y.1.val+1)*(if y.2 then 1 else 0) := by
          unfold Events.edit;split <;> simp
        have h₅ : (Events.edit S.h y).2.2 = S.h y.1*(if y.2 then 1 else 0) := by
          unfold Events.edit;split <;> simp
        have hy : y.1.val < n := y.1.isLt
        rw [dite_eq_left hj]
        split
        next hx =>
          apply use_branch (hm.equal (lit 0)) hx
          rw [h₃]
          exact write_value he ((hu.add (lit 1)).mul hd) (by split <;> simp; omega)
        next hx =>
          apply skip_branch (hm.equal (lit 0)) hx
          split
          next hz =>
            apply use_branch (hm.equal (lit 1)) hz
            rw [h₄]
            exact write_value he ((hu.add (lit 1)).mul ha) (by split <;> simp; omega)
          next hz =>
            apply skip_branch (hm.equal (lit 1)) hz
            rw [h₅]
            exact write_value he (hh.mul ha) (by split <;> simp [v.heights])

end DSA.RAM.Peak.Order
