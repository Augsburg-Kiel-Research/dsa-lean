/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupDepth

@[expose] public section

namespace DSA.RAM.Grouping
open DSA.Box DSA.Box.Auxiliary DSA.Box.Ordinary Finset
open DSA.Machine DSA.Machine.Tiny DSA.Machine.Tiny.Forest

variable {ι : Type} {X : Instance ι} {τ a b m : ℚ} {A S : Finset ι}
    {k l : ℕ} {f g : ι → ℕ} {D E : ℚ → Prop}

variable [DecidableEq ι] {xs : List ι}

/-- The pending requests are scanned once. A row is opened exactly
when every earlier row fails. The load vector is updated in place. -/
structure Table (ι : Type) where
  count : ℕ
  row : ι → ℕ
  used : ℕ → ℚ

def Table.next (t : Table ι) (B z : ℚ) : ℕ :=
  ((List.range t.count).find? fun j => decide (t.used j + z ≤ B)).getD t.count

def Table.put (t : Table ι) (i : ι) (j : ℕ) (z : ℚ) : Table ι :=
  ⟨if j = t.count then t.count + 1 else t.count,
   Function.update t.row i j, Function.update t.used j (t.used j+z)⟩

def place (X : Instance ι) (τ : ℚ) (k : ℕ) (f : ι → ℕ) (old : ℕ → ℚ) :
    List ι → Table ι
  | [] => ⟨k,f,old⟩
  | i::ys =>
    let t := place X τ k f old ys
    t.put i (t.next (τ^18) (X.height i)) (X.height i)

structure Placed (X : Instance ι) (τ : ℚ) (k : ℕ) (f : ι → ℕ) (old : ℕ → ℚ)
    (S : Finset ι) (t : Table ι) : Prop where
  ext : Extension X.height S old k (τ^18) (τ^40) t.count t.row
  kept : ∀ i ∉ S, t.row i = f i
  load : ∀ j, t.used j = old j + added X.height S t.row j

variable {old : ℕ → ℚ} {t : Table ι} {i : ι} {j : ℕ}

theorem Placed.put (h : Placed X τ k f old S t) (hi : i ∉ S)
    (he : Extension X.height (insert i S) old k (τ^18) (τ^40)
      (if j = t.count then t.count+1 else t.count) (Function.update t.row i j)) :
    Placed X τ k f old (insert i S) (t.put i j (X.height i)) := by
  refine ⟨he,?_,?_⟩
  · intro l hl
    simp only [mem_insert,not_or] at hl
    exact (Function.update_of_ne hl.1 _ _).trans (h.kept _ hl.2)
  · intro l
    simp only [Table.put,added_insert hi]
    by_cases hj : j = l
    · subst l
      rw [Function.update_self,h.load,ite_eq_left rfl]
      ring
    · rw [Function.update_of_ne (Ne.symm hj),ite_eq_right hj,zero_add,h.load]

theorem place_spec (f : ι → ℕ) (ht : 0 < τ) (h1 : τ ≤ 1/1000)
    (hold : ∀ j < k, old j ≤ τ^18) (hz : ∀ j, k ≤ j → old j = 0)
    (hh : ∀ i, X.height i ≤ τ^40) (hn : xs.Nodup) :
    Placed X τ k f old xs.toFinset (place X τ k f old xs) := by
  induction xs with
  | nil =>
    simp only [place,List.toFinset_nil]
    refine ⟨⟨le_rfl,by simp,by simp,fun j hj => ?_,by simp⟩,by simp,by simp [added]⟩
    simpa [added] using hold j hj
  | cons i xs ih =>
    obtain ⟨hi,hx⟩ := List.nodup_cons.mp hn
    have hu := ih hx
    let u := place X τ k f old xs
    let test (j : ℕ) := decide (u.used j + X.height i ≤ τ^18)
    have hni : i ∉ xs.toFinset := by simpa
    have hc (j : ℕ) : test j = true ↔ old j + added X.height xs.toFinset u.row j +
        X.height i ≤ τ^18 := by simp only [test,u,hu.load,decide_eq_true_eq]
    rw [List.toFinset_cons,place]
    apply hu.put hni
    change Extension X.height _ _ _ _ _ (if u.next _ _ = u.count then _ else _) _
    cases he : (List.range u.count).find? test with
    | some j =>
      have hj := List.mem_range.mp (List.mem_of_find?_eq_some he)
      have hd : u.next (τ^18) (X.height i) = j := by unfold Table.next;rw [he];rfl
      rw [hd,ite_eq_right hj.ne]
      exact reuse hu.ext hni hj (X.pos i).le ((hc j).mp (List.find?_some he))
    | none =>
      have hd : u.next (τ^18) (X.height i) = u.count := by unfold Table.next;rw [he];rfl
      rw [hd,ite_eq_left rfl]
      refine fresh hu.ext hni (X.pos i).le (hh i)
        (pow_le_pow_of_le_one ht.le (by linarith) (by decide)) hz ?_
      rintro ⟨j,hj,hfit⟩
      have hb := List.find?_eq_none.mp he j (List.mem_range.mpr hj)
      simp [(hc j).mpr hfit] at hb

end DSA.RAM.Grouping
