/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupTests

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}
 {v : Mem} {M x y w c : ℕ} {probe : Cmd} {tag : ι ↪ ℕ} {u : ι} {xs : List ι} {α β p q : ℚ} {b r e f g : ℕ} {ys : List ι} {test : Exact.Guard} {pred : ι → Bool} {lo hi : ℕ}
open DSA.Box (active)

theorem KeyPair.whole (h : KeyPair B I m w (X.start u) (X.stop u))
    (hl : Code w α (m lo)) (hh : Code w β (m hi))
    (fl : Fit (reg lo) := by decide) (fh : Fit (reg hi) := by decide) :
    Checks B I m (whole lo hi) (fixed X α β u = true) 2 := by
  have t := register (B := B) (I := I) (rfl : m lo = m lo)
  have y := register (B := B) (I := I) (rfl : m hi = m hi)
  exact ((h.left.le t (by decide) fl).and (y.le h.right fh (by decide))).congr (by
    rw [h.first.le hl h.pos,hh.le h.last h.pos,fixed,decide_eq_true_eq])

theorem KeyPair.part (h : KeyPair B I m w (X.start u) (X.stop u))
    (hl : Code w α (m lo)) (hh : Code w β (m hi))
    (fl : Fit (reg lo) := by decide) (fh : Fit (reg hi) := by decide) :
    Checks B I m (part lo hi) (moves X α β u = true) 4 := by
  have t := register (B := B) (I := I) (rfl : m lo = m lo)
  have y := register (B := B) (I := I) (rfl : m hi = m hi)
  have hr := ((t.lt h.right fl (by decide)).and
    (h.left.lt y (by decide) fh)).and (h.whole hl hh fl fh).not
  exact hr.congr (by rw [hl.lt h.last h.pos,h.first.lt hh h.pos];simp [moves])

theorem Endpoints.decide (h : Endpoints X tag xs w m)
    (l : Lane a b d r) (hd : 4 < d) (ht : ∀ (n : Mem) (i : ι),
      KeyPair B I n w (X.start i) (X.stop i) →
      (∀ j < 41, j ≠ r → n j = m j) → Checks B I n test (pred i = true) c) :
    Decides B I m tag xs d r test pred c := by
  intro n hn i hi he
  exact ht n i ((h.pass hn hd l.dst l.top).keys _ _ hi he)
    (fun j hj hne => hn _ (Pass.reg (by omega) (by omega) (by omega) hne))

structure Source (X : Instance ι) (tag : ι ↪ ℕ) (xs : List ι)
    (w B a b : ℕ) (m : Mem) : Prop where
  times : Endpoints X tag xs w m
  len : m b = xs.length
  labels : ArrayOf m a tag xs
  bound : ∀ i ∈ xs, tag i ≤ B
  short : xs.length ≤ B

theorem Source.select (I : Words) (h : Source X tag xs w B a b m)
    (l : Lane a b d r) (hd : 4 < d) (ht : ∀ (n : Mem) (i : ι),
      KeyPair B I n w (X.start i) (X.stop i) →
      (∀ j < 41, j ≠ r → n j = m j) → Checks B I n test (pred i = true) c) :
    ∃ n, Runs B I (select a b d r test) m n (selectCost xs.length c) ∧
      Kept m d r xs.length tag (xs.filter pred) n :=
  select_spec I l h.len h.labels h.bound h.short (h.times.decide l hd ht)

theorem Source.keep (h : Source X tag xs w B a b m)
    (l : Lane a b d r) (hd : 4 < d) (hr : Area (Pass d r k) m n) :
    Source X tag xs w B a b n :=
  ⟨h.times.pass hr hd l.dst l.top,
    (hr _ (Pass.reg l.size l.away l.away' l.other)).trans h.len,
    h.labels.keep hr (fun i _ => Pass.col l.src l.dst l.sep l.top i _),h.bound,h.short⟩

end DSA.RAM.Grouping
