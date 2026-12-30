/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinReduction
public import DSA.QueueTape

@[expose] public section

/-!
# Uniform parameter polynomials

Each bound is accompanied by a binary computation as well as a
numerical polynomial-growth proof. This includes the upper bound
on the number of labels from the queue reduction.
-/
namespace DSA.Join.BatchPair.Tape
open Queue.Global
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

structure Polynomial (f : ℕ → ℕ) : Prop where
  time : ComputableInPolyTime f encNat encNat
  bound : PolyBounded id f

namespace Polynomial
variable {f g : ℕ → ℕ}

theorem num (k : ℕ) : Polynomial (fun _ => k) :=
  ⟨const _,PolyBounded.const _⟩

theorem var : Polynomial (fun n => n) :=
  ⟨id',PolyBounded.self⟩

theorem add (h : Polynomial f) (j : Polynomial g) : Polynomial (fun n => f n + g n) :=
  ⟨binary_add' h.time j.time,h.bound.add j.bound⟩

theorem mul (h : Polynomial f) (j : Polynomial g) : Polynomial (fun n => f n * g n) :=
  ⟨binary_mul' h.time j.time,h.bound.mul j.bound⟩

theorem pow (h : Polynomial f) (d : ℕ) : Polynomial (fun n => f n ^ d) :=
  ⟨binary_pow' h.time (const _),h.bound.pow d⟩

theorem labels (h : Polynomial f) : Polynomial (fun n => queueBound (f n)) := by
  have t := (num 4).mul h
  have k := ((num 150323855360001).mul (t.pow 2)).mul (t.add (num 1))
  have p := ((num 64).mul k).mul h
  have l := ((num 18350088194).mul t).mul (t.add (num 1))
  have b := (num 3).mul (((num 4).mul p).add (num 1))
  have d := (p.mul p).mul b
  exact k.mul (p.mul ((b.add (num 1)).mul ((l.add (num 1)).mul ((num 2).mul d))))

end Polynomial

def count (d : ℕ) := queueBound (4*d)+1
def accuracy (d : ℕ) := 128*d
def degree (M : ℕ → ℕ) (d : ℕ) := count d * M d * accuracy d ^ 2
def choice (c m k d : ℕ) := cells c m k (count d) (accuracy d)

theorem count_poly : Polynomial count :=
  (((Polynomial.num 4).mul Polynomial.var).labels).add (Polynomial.num 1)
theorem accuracy_poly : Polynomial accuracy := (Polynomial.num 128).mul Polynomial.var
theorem degree_poly {M : ℕ → ℕ} (hm : Polynomial M) : Polynomial (degree M) :=
  (count_poly.mul hm).mul (accuracy_poly.pow 2)

theorem choice_poly (c m k : ℕ) : Polynomial (choice c m k) := by
  have hr := ((Polynomial.num 128).mul count_poly).mul (accuracy_poly.pow 3)
  have hc := (Polynomial.num c).mul ((count_poly.mul hr).pow m)
  have ha := (Polynomial.num 2).mul accuracy_poly
  have hd := ha.mul (count_poly.mul ((Polynomial.num 8).mul hr))
  exact ((Polynomial.num 4).mul accuracy_poly).add (ha.mul ((hd.mul hc).pow k))

end DSA.Join.BatchPair.Tape
