/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinUnits

@[expose] public section

/-!
# Refinement of a split instance by units

Within each object's fiber, Euclidean division groups consecutive
units into the equal copies used by the lower integer sweep.
-/
namespace DSA.Join.Units
open Finset Copies
open scoped Classical

variable {ι κ : Type} {X : Instance ι} {u : ι → ℕ} {tag : ι → κ}
    {init e : κ → ℕ} {S : ℕ} {w : ι → ℕ}

def divide (hw : ∀ i, 0 < w i) (h : ∀ i, init (tag i)+1 = 2^e (tag i)*w i)
    (j : Item tag init) : Copy tag e :=
  ⟨j.1,⟨j.2.val/w j.1,(Nat.div_lt_iff_lt_mul (hw j.1)).mpr (j.2.isLt.trans_eq (h _))⟩⟩

theorem divided (hw : ∀ i, 0 < w i) (h : ∀ i, init (tag i)+1 = 2^e (tag i)*w i)
    (i : Copy tag e) :
    ∃ f : Fin (w i.1) → Item tag init, Function.Injective f ∧
      ∀ j, divide hw h j = i ↔ ∃ z, f z = j := by
  rcases i with ⟨i,x⟩
  let f (z : Fin (w i)) : Item tag init :=
    ⟨i,⟨w i*x.val+z.val,by
      rw [h,mul_comm (2^e (tag i))]
      exact (Nat.add_lt_add_left z.isLt _).trans_le
        (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ x.isLt)⟩⟩
  refine ⟨f,?_,?_⟩
  · intro j l he
    have eq := congrArg (fun u : Item tag init => u.2.val) he
    exact Fin.ext (Nat.add_left_cancel eq)
  · rintro ⟨j,y⟩
    constructor
    · intro hh
      have he : j = i := congrArg Sigma.fst hh
      subst j
      have hl : y.val/w i = x.val := congrArg (fun u : Copy tag e => u.2.val) hh
      refine ⟨⟨y.val%w i,Nat.mod_lt _ (hw _)⟩,?_⟩
      have heq : w i*x.val+y.val%w i = y.val := by rw [← hl,Nat.div_add_mod]
      exact congrArg (Sigma.mk i) (Fin.ext heq)
    · rintro ⟨z,hz⟩
      rw [← hz]
      have hv : (w i*x.val+z.val)/w i = x.val := by
        rw [add_comm,Nat.add_mul_div_left _ _ (hw _),Nat.div_eq_of_lt z.isLt,zero_add]
      exact congrArg (Sigma.mk i) (Fin.ext hv)

variable [Fintype ι]

theorem Plan.refines (p : Plan X u tag init S) (Y : Instance (Copy tag e)) (v : ι → ℕ)
    (hw : ∀ i, 0 < w i) (h : ∀ i, init (tag i)+1 = 2^e (tag i)*w i)
    (hs : ∀ j : Item tag init, size u tag init j = v j.1)
    (hl : ∀ i, Y.start i = X.start i.1) (hr : ∀ i, Y.stop i = X.stop i.1)
    (hc : ∀ i, Y.height i = w i.1 * (v i.1:ℚ)) :
    opt (p.atState (show init ≤ init from le_rfl)) ≤ opt Y := by
  apply Formed.monotone (f := divide hw h)
  refine ⟨fun j => hl _,fun j => hr _,fun i => ?_⟩
  obtain ⟨f,hf,he⟩ := divided hw h i
  have hh : fiber (divide hw h) i = univ.image f := by
    ext j
    simp [he]
  have hv (j) (hj : j ∈ fiber (divide hw h) i) :
      (p.atState (show init ≤ init from le_rfl)).height j = (v i.1:ℚ) := by
    have hu : j.1 = i.1 := congrArg Sigma.fst (mem_fiber.mp hj)
    change (size u tag init j:ℚ) = _
    rw [hs,hu]
  rw [sum_congr rfl hv,hh,sum_const,card_image_of_injective _ hf,card_univ,
    Fintype.card_fin,nsmul_eq_mul,hc]

end DSA.Join.Units
