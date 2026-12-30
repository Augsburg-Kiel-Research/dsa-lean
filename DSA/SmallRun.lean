/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallNode

@[expose] public section

/-!
# Executable small-loss recursion

The number of unassigned jobs decreases strictly in each call.
-/
namespace DSA.Box.Fine
open Finset

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {b s : ℕ}
    {P Q : Ledger ι} {xs : List ι}

def run (X : Instance ι) (b s : ℕ) : ℕ → Ledger ι → Ledger ι → List ι → Output ι
  | 0, _, _, _ | _, _, _, [] => ([],[])
  | n+1, P, Q, j :: ys =>
    let w := turn X b s P Q j ys
    let v := gaps X w.2.1 (run X b s n Q (P++w.1.1)) w.2.2.length w.2.2
    append w.1 v

theorem run_spec (hb : 0 < b) (hs : 0 < s) (n : ℕ)
    (hlen : xs.length ≤ n) (h : Node X b s P Q xs) :
    Works X b s (P++Q) xs (run X b s n P Q xs) := by
  induction n generalizing xs P Q with
  | zero =>
    have he : xs = [] := by simpa using hlen
    rw [he,run]
    exact works_empty h.ready
  | succ n ih =>
    cases xs with
    | nil => exact works_empty h.ready
    | cons j ys =>
      let w := turn X b s P Q j ys
      let v := gaps X w.2.1 (run X b s n Q (P++w.1.1)) w.2.2.length w.2.2
      have hw : Branch X b s P Q (j::ys) w := turn_spec hb hs h
      have hr : Works X b s (Q++(P++w.1.1)) w.2.2 v := by
        apply gaps_spec hw.ready hw.keys
        intro k zs hy hk
        exact ih (Nat.le_of_lt_succ (hy.length_le.trans_lt (hw.smaller.trans_le hlen)))
          (hw.child k zs hy hk)
      obtain ⟨yes,hyes,hperm⟩ := hw.part
      change Works X b s (P++Q) (j::ys) (append w.1 v)
      have hd : data (append w.1 v) = (data w.1).join (data v) := by
        simp [data,append,Cohort.join]
      refine ⟨hd.symm ▸ hyes.join hr.1 hperm,hr.2.perm ?_⟩
      simp only [append,List.append_assoc]
      exact List.perm_append_comm_assoc _ _ _

def assign (X : Instance ι) (b s : ℕ) (xs : List ι) := run X b s xs.length [] [] xs

theorem root (X : Instance ι) (b s : ℕ) (hn : xs.Nodup) : Node X b s [] [] xs :=
  ⟨hn,valid_nil _ _ _,valid_nil _ _ _,by simp [jobs],by simp [jobs],
    by simp,by simp [changing,touching,jobs]⟩

theorem assign_spec (X : Instance ι) (hb : 0 < b) (hs : 0 < s) (hn : xs.Nodup) :
    Correct X b s xs (data (assign X b s xs)) ∧
      Valid X b (cap b s + cap b s) (assign X b s xs).1 := by
  have h := run_spec hb hs xs.length le_rfl (root X b s hn)
  exact ⟨h.1,by simpa [assign] using h.2⟩

end DSA.Box.Fine
