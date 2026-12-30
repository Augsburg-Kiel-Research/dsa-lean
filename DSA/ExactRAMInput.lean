/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ExactRAMStream
public import DSA.ExactRAMPrint

@[expose] public section

namespace DSA.RAM.Exact

/-! The three header words are K, the event count, and n. A
triple (0,i+1,h) introduces job i and (i+1,0,0) removes it.
The lookup scan selects a matching slot in either case. -/

variable {B n r j : ℕ} {S : Stream} {m : Mem}

namespace Stream

def field (S : Stream) (n i : ℕ) :=
  if i = 0 then S.K else
  if i = 1 then S.N else
  if i = 2 then n else
    let d := S.change ((i-3)/3)
    if i%3 = 0 then d.1 else if i%3 = 1 then d.2.1 else d.2.2

def data (S : Stream) (n : ℕ) : Words :=
  Array.ofFn (fun i : Fin (S.N*3+3) => S.field n i.val)

theorem data_length (S : Stream) (n : ℕ) : (S.data n).size = S.N*3+3 := by simp [data]

theorem load_eq (S : Stream) (n : ℕ) (hj : j < S.N*3+3) :
    load (S.data n) j = S.field n j := by
  simp [load,data,hj]

def Short (S : Stream) (B : ℕ) :=
  ∀ r < S.N, (S.change r).1 ≤ B ∧ (S.change r).2.1 ≤ B ∧ (S.change r).2.2 ≤ B

theorem Short.valid (h : S.Short B) (e : Enough B S.rows n) : Valid B (S.data n) := by
  intro i
  by_cases hi : i < S.N*3+3
  · rw [load_eq _ _ hi,field]
    split
    · exact e.count
    split
    · exact e.rows
    split
    · exact e.jobs
    obtain ⟨ha,hb,hc⟩ := h ((i-3)/3) (by omega)
    dsimp only
    split
    · exact ha
    split <;> assumption
  have hn : (S.data n).size ≤ i := by rw [data_length];omega
  simp [load,Array.getElem?_eq_none hn]

theorem Short.line_bound (h : S.Short B) (hr : r ≤ S.N) (j : ℕ) :
    (S.line r j).1 ≤ B ∧ (S.line r j).2 ≤ B := by
  induction r with
  | zero => simp [line]
  | succ r ih =>
    rw [line,patch]
    by_cases he : j = target S.K (S.line r) (S.change r).1 S.K
    · rw [he,Function.update_self]
      exact (h _ hr).2
    rw [Function.update_of_ne he]
    exact ih (by omega)

end Stream

namespace Events

variable {K : ℕ} {e : Events n} {h : Fin n → ℕ} {X : Instance (Fin n)}

theorem small (hi : X.Integral h) (hk : X.peak ≤ K) (w : Enough B (e.source h K).rows n) :
    (e.source h K).Short B := by
  intro r hr
  have hu (i : Fin n) : h i ≤ B := by
    have hh := (X.height_le_peak i).trans hk
    rw [hi] at hh
    exact (show h i ≤ K by exact_mod_cast hh).trans w.count
  change r < 2*n at hr
  simp only [source,dite_eq_left hr,edit]
  have hn : (e ⟨r,hr⟩).1.val+1 ≤ B := (e ⟨r,hr⟩).1.isLt.trans_le w.jobs
  split <;> simp [hu,hn]

end Events

open Term

def lookup (offset : ℕ) : E := E.read (reg 7 * E.lit 3 + E.lit offset)

theorem edit_first (he : m 7 = r) (hr : r < S.N) :
    Term B (S.data n) m (lookup 3) (S.change r).1 := by
  refine (((register he).mul (lit 3)).add (lit 3)).read ?_ ?_
  · rw [Stream.data_length];omega
  rw [Stream.load_eq _ _ (by omega),Stream.field]
  simp [show r*3+3 ≠ 1 by omega,show r*3+3 ≠ 2 by omega,
    show (r*3+3)%3 = 0 by omega]

theorem edit_second (he : m 7 = r) (hr : r < S.N) :
    Term B (S.data n) m (lookup 4) (S.change r).2.1 := by
  refine (((register he).mul (lit 3)).add (lit 4)).read ?_ ?_
  · rw [Stream.data_length];omega
  rw [Stream.load_eq _ _ (by omega),Stream.field]
  simp [show r*3+4 ≠ 1 by omega,show r*3+4 ≠ 2 by omega,
    show (r*3+4)%3 = 1 by omega,show (r*3+1)/3 = r by omega]

theorem edit_last (he : m 7 = r) (hr : r < S.N) :
    Term B (S.data n) m (lookup 5) (S.change r).2.2 := by
  refine (((register he).mul (lit 3)).add (lit 5)).read ?_ ?_
  · rw [Stream.data_length];omega
  rw [Stream.load_eq _ _ (by omega),Stream.field]
  simp [show r*3+5 ≠ 1 by omega,show r*3+5 ≠ 2 by omega,
    show (r*3+5)%3 = 2 by omega,show (r*3+2)/3 = r by omega]

end DSA.RAM.Exact
