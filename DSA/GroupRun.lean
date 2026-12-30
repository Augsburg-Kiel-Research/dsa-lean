/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupAdvance

@[expose] public section

namespace DSA.RAM.Grouping
open DSA.Box DSA.Box.Auxiliary DSA.Box.Ordinary Finset
open DSA.Machine DSA.Machine.Tiny DSA.Machine.Tiny.Forest

variable {ι : Type} {X : Instance ι} {τ a b m : ℚ} {A S : Finset ι}
    {k l : ℕ} {f g : ι → ℕ} {D E : ℚ → Prop}

open DSA.Machine.Boxing.Outer (Answer combine)
variable [DecidableEq ι] {r : ℕ} {tag : ι ↪ ℕ}

variable [Fintype ι] {c : Call ι}

structure Result where
  out : Answer
  records : ℕ
  widest : ℕ

def run (X : Instance ι) (tag : ι ↪ ℕ) (τ : ℚ) : ℕ → Call ι → Result
  | 0, _ => ⟨([],[]),0,0⟩
  | r+1, c =>
    if c.todo.isEmpty then ⟨([],[]),0,0⟩ else
    let q := split X tag τ c
    let l := run X tag τ r q.left
    let u := run X tag τ r q.right
    ⟨q.finish l.out u.out,c.size+l.records+u.records,max c.count (max l.widest u.widest)⟩

theorem Ready.empty (u : Assumptions X τ) (h : Ready X τ 0 A c) : c.todo = [] := by
  by_contra hn
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ hn
  have ha := (h.complete i hi _ (X.active_start i)).1
  have hb : X.stop i ≤ c.hi := by
    refine le_of_not_gt fun hlt => ?_
    have he : X.Active i c.hi := ⟨(h.complete i hi _ (X.active_start i)).2.le,hlt⟩
    exact lt_irrefl _ (h.complete _ hi _ he).2
  linarith [u.wide i,h.depth.base]

omit [Fintype ι] in
theorem Ready.solved_nil (tag : ι ↪ ℕ) (h : Ready X τ r A c) (he : c.todo = []) :
    Correct X tag τ A c ([],[]) := by
  unfold Correct
  rw [he]
  exact Solved.empty h.valid.bound h.valid.capacity

theorem run_spec (tag : ι ↪ ℕ) (u : Assumptions X τ) (h : Ready X τ r A c) :
    let z := run X tag τ r c
    Correct X tag τ A c z.out ∧ z.records ≤ r*c.size ∧ (z.widest:ℚ)*τ^18 ≤ 2 := by
  induction r generalizing c A with
  | zero =>
    exact ⟨h.solved_nil tag (h.empty u),by simp [run],by simp [run]⟩
  | succ r ih =>
    rw [run]
    split
    · rename_i he
      exact ⟨h.solved_nil tag (List.isEmpty_iff.mp he),Nat.zero_le _,by simp⟩
    obtain ⟨B,h₁,h₂,hw,hres⟩ := split_spec tag u h
    obtain ⟨hl,hl',hl''⟩ := ih h₁
    obtain ⟨hr,hr',hr''⟩ := ih h₂
    refine ⟨hres _ _ hl hr,?_,?_⟩
    · dsimp only
      have hh := Nat.mul_le_mul_left r hw
      rw [mul_add] at hh
      rw [Nat.succ_mul]
      omega
    · simp only [Nat.cast_max,max_mul_of_nonneg _ _ (pow_nonneg u.pos.le 18),max_le_iff]
      exact ⟨h.limit,hl'',hr''⟩

end DSA.RAM.Grouping
