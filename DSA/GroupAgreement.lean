/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupSendRAM

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}
 {v : Mem} {M x y w c : ℕ} {probe : Cmd} {tag : ι ↪ ℕ} {u : ι} {xs : List ι} {α β p q : ℚ} {b r e g : ℕ} {ys : List ι} {f : ι → ℕ} {mass : ℕ → ℚ}
variable {history : History ι} {R N : ℕ} {P Q : ℕ → Prop} {rs : List ι}
variable {g : ι → ℕ} {t' : Table ι}

/-- The global table may retain assignments on the completed sibling.
Only the changing requests' rows are consulted in a later node. -/
theorem collect_congr (X : Instance ι) (mass : ℕ → ℚ) (he : ∀ i ∈ xs, f i = g i) :
    collect X f mass xs = collect X g mass xs := by
  induction xs generalizing mass with
  | nil => rfl
  | cons i xs ih =>
    rw [collect,collect,List.foldl_cons,List.foldl_cons,he i List.mem_cons_self]
    exact ih _ (fun j hj => he _ (List.mem_cons_of_mem _ hj))

theorem Table.next_congr (hc : t.count = t'.count) (hu : t.used = t'.used) (y z : ℚ) :
    t.next y z = t'.next y z := by rw [Table.next,Table.next,hc,hu]

variable [DecidableEq ι]

theorem place_frame (X : Instance ι) (τ : ℚ) (mass : ℕ → ℚ) (k : ℕ) (f g : ι → ℕ)
    (xs : List ι) :
    let a := place X τ k f mass xs
    let b := place X τ k g mass xs
    a.count = b.count ∧ a.used = b.used ∧
      (∀ i ∈ xs, a.row i = b.row i) ∧ (∀ i ∉ xs, a.row i = f i) := by
  induction xs with
  | nil => simp [place]
  | cons i xs ih =>
    obtain ⟨hl,hu,ha,hb⟩ := ih
    simp only [place,Table.put,Table.next_congr hl hu,hu,hl]
    refine ⟨trivial,trivial,?_,?_⟩
    · intro j hj
      by_cases he : j = i
      · subst j;rw [Function.update_self,Function.update_self]
      rw [Function.update_of_ne he,Function.update_of_ne he]
      exact ha j ((List.mem_cons.mp hj).resolve_left he)
    · intro j hj
      simp only [List.mem_cons,not_or] at hj
      rw [Function.update_of_ne hj.1]
      exact hb j hj.2

theorem stack_frame (X : Instance ι) (τ : ℚ) (k : ℕ) (rs : List ι)
    (he : ∀ i ∈ history.moving, f i = g i) :
    let a := stack X τ k f history rs
    let b := stack X τ k g history rs
    a.count = b.count ∧ (∀ i ∈ history.moving++rs, a.row i = b.row i) ∧
      ∀ i ∉ rs, a.row i = f i := by
  have hh : history.load X f k τ = history.load X g k τ := by
    unfold History.load
    rw [collect_congr _ _ he]
  unfold stack
  rw [hh]
  obtain ⟨hc,_,ha,hb⟩ := place_frame X τ (history.load X g k τ) k f g rs
  refine ⟨hc,?_,hb⟩
  intro i hi
  by_cases hr : i ∈ rs
  · exact ha i hr
  rw [hb i hr,(place_frame X τ (history.load X g k τ) k g f rs).2.2.2 i hr]
  exact he i ((List.mem_append.mp hi).resolve_right hr)

end DSA.RAM.Grouping
