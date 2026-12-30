/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.TwoObserve

@[expose] public section

/-!
# From a sequence of physical changes to a logical history
-/

namespace DSA.Hardness.Two
open Tests

variable {m q h n : ℕ} {R : Type} {r : History m R}

private theorem opposite {a b : Fin 4} (adj : a.val+1 = b.val ∨ b.val+1 = a.val) :
    tall b = !(tall a) := by
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd adj (by decide)

theorem gate_read {u : Gate m} (hu : u.Valid) (even : n % 2 = 0)
    (start : r.ht n = normal m h) (inj : Inj (r.x n))
    (p : Along (Observe r q h) n u.steps) :
    (n+u.steps.length) % 2 = 0 ∧ r.ht (n+u.steps.length) = normal m h ∧
    Inj (r.x (n+u.steps.length)) ∧
    Walk q (r.x n) (equalHeight m) u.code (r.x (n+u.steps.length)) (equalHeight m) := by
  cases u with
  | link =>
    simp only [Gate.steps,switch,along_cons] at p
    obtain ⟨p₁,p₂,_⟩ := p
    change (n+2) % 2 = 0 ∧ r.ht (n+2) = _ ∧ Inj (r.x (n+2)) ∧
      Walk q _ _ (sync m) (r.x (n+2)) _
    refine ⟨by omega,?_,p₂.inj,
      .cons (y := r.x (n+1)) (k := equalHeight m) inj ?_ p₁.stay p₁.order ?_
        (.cons (y := r.x (n+2)) (k := equalHeight m) p₁.inj ?_ p₂.stay p₂.order ?_
          (.nil p₂.inj))⟩
    · funext i j
      rw [p₂.ht,p₁.ht,start]
      fin_cases i <;> rfl
    all_goals simp [equalHeight,Act.height]
  | check a b f g =>
    change a.val+1 = b.val ∨ b.val+1 = a.val at hu
    have ne : a ≠ b := by omega
    have hb := opposite hu
    cases ha : tall a <;> simp only [Gate.steps,ha,Bool.false_eq_true,ite_false,ite_true] at p ⊢
    · obtain ⟨final,mid,last,xy,yz,ok⟩ := six_read ha (by simp [hb,ha]) even start p
      refine ⟨?_,final,last,Walk.tested_pair ne inj mid last xy yz (fun i => (ok i).le)⟩
      change (n+6) % 2 = 0
      omega
    · obtain ⟨final,mid,last,xy,yz,ok⟩ := six_read (by simp [hb,ha]) ha even start p
      refine ⟨?_,final,last,Walk.tested_pair ne inj mid last xy.reverse yz.reverse ?_⟩
      · change (n+6) % 2 = 0
        omega
      · intro i
        have e := ok i
        rw [complement_get,complement_get] at e
        have := f.bound (r.x (n+2) a i)
        omega

theorem logical_walk {G : List (Gate m)} (valid : ∀ u ∈ G, u.Valid) (even : n % 2 = 0)
    (start : r.ht n = normal m h) (inj : Inj (r.x n))
    (p : Along (Observe r q h) n (steps G)) :
    Walk q (r.x n) (equalHeight m) (code G) (r.x (n+(steps G).length)) (equalHeight m) := by
  induction G generalizing n with
  | nil => exact .nil inj
  | cons u G ih =>
    rw [List.forall_mem_cons] at valid
    change Along _ n (u.steps ++ steps G) at p
    obtain ⟨le,ri⟩ := along_append.mp p
    obtain ⟨he,hf,hi,left⟩ := gate_read valid.1 even start inj le
    have right := ih valid.2 he hf hi ri
    change Walk q _ _ (u.code ++ code G) (r.x (n+(u.steps ++ steps G).length)) _
    rw [List.length_append,← Nat.add_assoc]
    exact left.append right

end DSA.Hardness.Two
