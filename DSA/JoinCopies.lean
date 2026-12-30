/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinComparison
public import DSA.JoinSplit
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-!
# Power-of-two refinement of queue objects

A state assigns an exponent to each queue. Every object of that
queue has 2^e consecutive copies of equal height. Lowering just
one exponent pairs neighbors within each fiber. This preserves
the exact load and the two endpoint orders.
-/

namespace DSA.Join.Copies
open Finset
open scoped Classical

variable {ι κ : Type}

abbrev Copy (tag : ι → κ) (e : κ → ℕ) := Σ i : ι, Fin (2^e (tag i))

def each (X : Instance ι) (tag : ι → κ) (e : κ → ℕ) (i : ι) : ℚ :=
  X.height i / 2^e (tag i)

def refineBy (X : Instance ι) (tag : ι → κ) (e : κ → ℕ) : Instance (Copy tag e) where
  start i := X.start i.1
  stop i := X.stop i.1
  height i := each X tag e i.1
  valid i := X.valid _
  pos i := div_pos (X.pos _) (by positivity)

def label (tag : ι → κ) (e : κ → ℕ) (i : Copy tag e) := tag i.1

variable {X : Instance ι} {tag : ι → κ} {e g : κ → ℕ} {q : κ}

theorem compatible (h : Queue.Compatible X tag) (e : κ → ℕ) :
    Queue.Compatible (refineBy X tag e) (label tag e) := by
  intro i j he
  obtain ⟨hh,hg⟩ := h i.1 j.1 he
  change tag i.1 = tag j.1 at he
  exact ⟨by simp [refineBy,each,he,hh],hg⟩

theorem uniform (h : Queue.Compatible X tag) (e : κ → ℕ) {i j : ι} (he : tag i = tag j) :
    each X tag e i = each X tag e j := by simp [each,(h i j he).1,he]

variable [Fintype ι]

theorem grouping (X : Instance ι) (tag : ι → κ) (e : κ → ℕ) :
    Formed (refineBy X tag e) X Sigma.fst := by
  refine ⟨fun _ => rfl,fun _ => rfl,fun i => ?_⟩
  let f (k : Fin (2^e (tag i))) : Copy tag e := ⟨i,k⟩
  have he : fiber (@Sigma.fst ι (fun j => Fin (2^e (tag j)))) i = univ.image f := by
    ext ⟨j,l⟩
    rw [mem_fiber,mem_image]
    constructor
    · intro h
      change j = i at h
      subst j
      exact ⟨l,mem_univ _,rfl⟩
    · rintro ⟨_,_,hh⟩
      exact (congrArg Sigma.fst hh).symm
  rw [he,sum_image (by intro k _ l _ hk; simpa [f] using hk)]
  change X.height i = ∑ _ : Fin (2^e (tag i)), X.height i / 2^e (tag i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    mul_div_cancel₀ _ (by positivity)]

theorem zero_opt (X : Instance ι) (tag : ι → κ) :
    opt (refineBy X tag 0) = opt X := by
  apply le_antisymm (grouping X tag 0).monotone
  obtain ⟨y,hy⟩ := opt_feasible (refineBy X tag 0)
  let f (i : ι) : Copy tag 0 := ⟨i,⟨0,by simp⟩⟩
  have he (i) : (refineBy X tag 0).height (f i) = X.height i := by simp [refineBy,each,f]
  apply opt_le
  refine ⟨fun i => y (f i),hy.nonneg,fun i => hy.bottom _,fun i => ?_,fun i j hn hm => ?_⟩
  · rw [← he i]
    exact hy.top _
  · rw [← he i,← he j]
    exact hy.sep (f i) (f j) (fun h => hn (congrArg Sigma.fst h)) hm

structure Step (e g : κ → ℕ) (q : κ) : Prop where
  drop : e q = g q + 1
  rest : ∀ r, r ≠ q → e r = g r

omit [Fintype ι] in
theorem Step.factor (h : Step e g q) (r) :
    2^e r = 2^g r * (if r = q then 2 else 1 : ℕ) := by
  by_cases he : r = q
  · simp [he,h.drop,pow_succ]
  · simp [he,h.rest r he]

noncomputable def Step.parent (h : Step e g q) (tag : ι → κ) (i : Copy tag e) : Copy tag g :=
  ⟨i.1,⟨i.2.val/(if tag i.1 = q then 2 else 1),by
    apply (Nat.div_lt_iff_lt_mul (by split <;> decide)).mpr
    exact i.2.isLt.trans_eq (h.factor _)⟩⟩

omit [Fintype ι] in
theorem Step.preimage (h : Step e g q) (tag : ι → κ) (i : Copy tag g) :
    let k := if tag i.1 = q then 2 else 1
    ∃ f : Fin k → Copy tag e, Function.Injective f ∧
      ∀ j, h.parent tag j = i ↔ ∃ z, f z = j := by
  rcases i with ⟨i,x⟩
  let k := if tag i = q then 2 else 1
  let f (z : Fin k) : Copy tag e :=
    ⟨i,⟨k*x.val+z.val,by
      rw [h.factor,mul_comm (2^g (tag i))]
      exact (Nat.add_lt_add_left z.isLt _).trans_le
        (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ x.isLt)⟩⟩
  refine ⟨f,?_,?_⟩
  · intro j l he
    have eq := congrArg (fun u : Copy tag e => u.2.val) he
    exact Fin.ext (Nat.add_left_cancel eq)
  · rintro ⟨j,y⟩
    constructor
    · intro hh
      have he : j = i := congrArg Sigma.fst hh
      subst j
      have hl : y.val/k = x.val := congrArg (fun u : Copy tag g => u.2.val) hh
      refine ⟨⟨y.val%k,Nat.mod_lt _ (by unfold k; split <;> decide)⟩,?_⟩
      have heq : k*x.val+y.val%k = y.val := by rw [← hl,Nat.div_add_mod]
      exact congrArg (Sigma.mk i) (Fin.ext heq)
    · rintro ⟨z,hz⟩
      rw [← hz]
      have hv : (k*x.val+z.val)/k = x.val := by
        have := z.isLt
        change z.val < k at this
        unfold k at *
        split at this <;> split <;> omega
      exact congrArg (Sigma.mk i) (Fin.ext hv)

theorem Step.fiber_size (h : Step e g q) (tag : ι → κ) (i : Copy tag g) :
    (fiber (h.parent tag) i).card = if tag i.1 = q then 2 else 1 := by
  obtain ⟨f,hf,he⟩ := h.preimage tag i
  have hh : fiber (h.parent tag) i = univ.image f := by
    ext j
    simp [he]
  rw [hh,card_image_of_injective _ hf,card_univ,Fintype.card_fin]

theorem Step.formed (h : Step e g q) (X : Instance ι) (tag : ι → κ) :
    Formed (refineBy X tag e) (refineBy X tag g) (h.parent tag) := by
  refine ⟨fun _ => rfl,fun _ => rfl,fun i => ?_⟩
  have hh (j) (hj : j ∈ fiber (h.parent tag) i) : (refineBy X tag e).height j = each X tag e i.1 := by
    have hu : j.1 = i.1 := congrArg Sigma.fst (mem_fiber.mp hj)
    exact congrArg (each X tag e) hu
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,h.fiber_size]
  change each X tag g i.1 = _
  by_cases he : tag i.1 = q
  · rw [ite_eq_left he,each,each,he,h.drop,pow_succ]
    push_cast
    ring
  · simp [he,each,h.rest _ he]

omit [Fintype ι] in
theorem Step.label (h : Step e g q) (tag : ι → κ) (i : Copy tag e) :
    Copies.label tag g (h.parent tag i) = Copies.label tag e i := rfl

end DSA.Join.Copies
