/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMOrderTriples

@[expose] public section

namespace DSA.RAM.Peak.Order
open Exact Exact.Term Block
open scoped DSA.RAM.Block

variable {n B : ℕ} {S : Sheet n} {a : Header} {e : Events n}

def pairIndex := (reg 7 - E.lit 5) / E.lit 2
def pairEnd := E.lit 4 * jobs + E.lit 5
def pairHeight := heightAt (jobAt pairIndex)

def pairs :=
  branch .equal (reg 7) (.lit 0) (storeAt amount) <|
  branch .equal (reg 7) (.lit 1) (storeAt jobs) <|
  branch .equal (reg 7) (.lit 2) (storeAt (reg 12)) <|
  branch .equal (reg 7) (.lit 3) (storeAt (reg 13)) <|
  branch .equal (reg 7) (.lit 4) (storeAt (reg 14)) <|
  branch .less (reg 7) pairEnd
    (branch .equal (reg 7 % E.lit 2) (.lit 1)
      (storeAt (pairHeight * begun pairIndex))
      (storeAt (pairHeight * ended pairIndex)))
    (storeAt (heightAt (reg 7 - pairEnd)))

def peakResult (S : Sheet n) (e : Events n) (a : Header) (i : Fin (5*n+5)) :=
  entry e S.h a i.val

theorem peak_result (S : Sheet n) (e : Events n) (a : Header) :
    (output (peakResult S e a)).toArray = encodeInput (data e S.h a) := by
  apply Array.ext
  · simp [output,encodeInput,data]
  intro i hi _
  simp only [output,encodeInput,data,peakResult,List.getElem_toArray,
    List.getElem_ofFn,Array.getElem_map,Array.getElem_ofFn,Int.ofNat_eq_natCast]

theorem pairs_fill (v : Room S B) (ha : Bounded a B) :
    Fills B S e a (peakResult S e a) pairs 8 := by
  intro i hi m h
  have he := h.current
  have hb := v.jobs
  have hr := register (B := B) (I := S.data) he
  simp only [pairs,peakResult,entry]
  split
  next hx =>
    apply use_branch (hr.equal (lit 0)) hx
    exact write_value he amount_term (by omega)
  next h₀ =>
    apply skip_branch (hr.equal (lit 0)) h₀
    split
    next hx =>
      apply use_branch (hr.equal (lit 1)) hx
      exact write_value he jobs_term (by omega)
    next h₁ =>
      apply skip_branch (hr.equal (lit 1)) h₁
      split
      next hx =>
        apply use_branch (hr.equal (lit 2)) hx
        exact write_value he (register h.config.1) ha.1
      next h₂ =>
        apply skip_branch (hr.equal (lit 2)) h₂
        split
        next hx =>
          apply use_branch (hr.equal (lit 3)) hx
          exact write_value he (register h.config.2.1) ha.2.1
        next h₃ =>
          apply skip_branch (hr.equal (lit 3)) h₃
          split
          next hx =>
            apply use_branch (hr.equal (lit 4)) hx
            exact write_value he (register h.config.2.2) ha.2.2
          next h₄ =>
            apply skip_branch (hr.equal (lit 4)) h₄
            have hz := ((lit 4).mul (jobs_term (B := B) (S := S) (m := m))).add (lit 5)
            split
            next hx =>
              apply use_branch (hr.lt hz) hx
              have hj : (i-5)/2 < 2*n := by omega
              have ht := (hr.sub (lit 5) (by omega)).div (lit 2) (by decide)
              obtain ⟨_,hh,hd,hb⟩ := fields h ht hj
              have hm := hr.mod (lit 2) (by decide)
              let y := e ⟨(i-5)/2,hj⟩
              have h₅ : change e S.h ((i-5)/2) =
                  (S.h y.1*(if y.2 then 1 else 0),S.h y.1*(if y.2 then 0 else 1)) := by
                simp only [change,dite_eq_left hj,y];split <;> simp
              rw [h₅]
              split
              next hy =>
                apply use_branch (hm.equal (lit 1)) hy
                exact write_value he (hh.mul hb) (by split <;> simp [v.heights])
              next hy =>
                apply skip_branch (hm.equal (lit 1)) hy
                exact write_value he (hh.mul hd) (by split <;> simp [v.heights])
            next hx =>
              apply skip_branch (hr.lt hz) hx
              have hj : i-(4*n+5) < n := by omega
              rw [dite_eq_left hj]
              exact write_value he (height_term (hr.sub hz (by omega)) hj) (v.heights _)

end DSA.RAM.Peak.Order
