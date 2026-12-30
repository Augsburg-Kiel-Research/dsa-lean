/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ExactRAMCopy

@[expose] public section

namespace DSA.RAM.Exact

open Block Term
open scoped DSA.RAM.Block

variable {B n r : ℕ} {S : Stream} {m t : Mem} {X : Instance (Fin n)} {h : Fin n → ℕ}

def makeRow := select ▷ scan 9 (reg 0) copySlot
def makeCost (K : ℕ) := selectCost K + (1+(K*(5+1+1)+1))
def prepareRows := setup ▷ scan 7 (reg 1) makeRow
def prepCost (S : Stream) := 7+(1+(S.N*(makeCost S.K+1+1)+1))

theorem Copy.complete (h : Copy S n r S.K m) : Prefix S n (r+1) (write m 7 (r+1)) := by
  have hw := Keep.write (l := 7) m 7 (r+1)
  refine ⟨h.pre.cfg.copy hw.before,?_,h.pre.blank.stable hw,write_eq ..⟩
  apply Listed.stable _ hw
  intro s hs j hj
  by_cases he : s = r+1
  · subst s; exact h.done _ hj
  exact h.pre.old _ (by omega) _ hj

theorem make_row (hs : S.Short B) (e : Enough B S.rows n)
    (h : Prefix S n r m) (hr : r < S.N) :
    ∃ t, Runs B (S.data n) makeRow m t (makeCost S.K) ∧ t 7 = r ∧
      Prefix S n (r+1) (write t 7 (r+1)) := by
  obtain ⟨v,hv,hu,hd⟩ := select_run e h hr
  have hw := Keep.write (l := 8) v 9 0
  have hi : Copy S n r 0 (write v 9 0) :=
    ⟨hu.stable hw,by simp [write,hd],write_eq ..,by intro j hj;omega⟩
  have hb (j : ℕ) (_ : j ≤ S.K) (t : Mem) (ht : Copy S n r j t) :
      t 9 = j ∧ Term B (S.data n) t (reg 0) S.K := ⟨ht.index,register ht.pre.cfg.count⟩
  have hg (j : ℕ) (hj : j < S.K) (t : Mem) (ht : Copy S n r j t) := ht.place hs hr hj
  obtain ⟨u,hc,ha⟩ := scanning _ hb e.count hg hi
  have hg' := hv.seq hc
  exact ⟨_,hg',ha.pre.row,ha.complete⟩

theorem prepare_rows (hs : S.Short B) (e : Enough B S.rows n) :
    ∃ t, Runs B (S.data n) prepareRows empty t (prepCost S) ∧ Env S.rows n t ∧ Blank S.rows t := by
  obtain ⟨v,hv,hi⟩ := setup_run e
  have hb (r : ℕ) (_ : r ≤ S.N) (t : Mem) (ht : Prefix S n r t) :
      t 7 = r ∧ Term B (S.data n) t (reg 1) S.N := ⟨ht.row,register ht.cfg.rows⟩
  have hg (r : ℕ) (hr : r < S.N) (t : Mem) (ht : Prefix S n r t) := make_row hs e ht hr
  obtain ⟨u,hc,ha⟩ := scanning _ hb e.rows hg hi
  have hg' := hv.seq hc
  exact ⟨_,hg',⟨ha.cfg,ha.old⟩,ha.blank⟩

def compute := prepareRows ▷ solve
def code := compute ▷ writeAll
def program := code.program

def units (S : Stream) (n : ℕ) := prepCost S + solveCost S.rows + printCost n
def fuel (S : Stream) (n : ℕ) := timeBound code (units S n*tick (budget S.rows n))

theorem run (H : S.rows.Layout X h) (hs : S.Short (budget S.rows n)) :
    let s := runFor program (encodeInput (S.data n)) (fuel S n)
    s.status = .halted ∧ s.time ≤ fuel S n ∧ ∃ (y : Fin n → ℕ) (C : ℕ),
      result s = output y ∧ X.Optimal (fun i => (y i:ℝ)) C := by
  have e := enough S.rows n
  have hI := hs.valid e
  obtain ⟨t,ht,he,hz⟩ := prepare_rows hs e
  obtain ⟨u,hu,hc,y,C,hy,ho,_⟩ := solve_spec (I := S.data n) H e he hz
  have hh := ht.seq hu
  obtain ⟨v,hv,hvo,hvm,hb⟩ := hh hI (fun _ => Nat.zero_le _) {} (fun _ => rfl)
  obtain ⟨w,hw,heq⟩ := print_run hI hb hvm hvo hy hc.jobs
  have hg := hv.seq hw
  have ha : Exec (encodeInput (S.data n)) code {} w (units S n*tick (budget S.rows n)) := by
    rw [units,add_mul]
    exact hg
  obtain ⟨halt,heq',hf⟩ := executes ha
  exact ⟨halt,hf,y,C,heq'.trans heq,ho⟩

end DSA.RAM.Exact
