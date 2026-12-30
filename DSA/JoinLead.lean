/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinCone

@[expose] public section

/-!
# Labels from the first coordinate subspace meeting an open cone

The minimal dimension forces a unique sign at the last coordinate.
Indeed, combining witnesses of opposite signs would lower the
dimension by one. This argument also rules out complementary labels
for nested faces.
-/

namespace DSA.Join.Tucker
open Finset
open scoped Classical

variable {m n k : ℕ} {S T : Face} {w : Rows m} {a c : Coeff m} {v u : Vertex}

def Bound (a : Coeff m) (k : ℕ) := ∀ i : Fin m, k ≤ i.val → a i = 0

theorem Bound.mono (h : Bound a k) {j : ℕ} (hj : k ≤ j) : Bound a j :=
  fun i hi => h i (hj.trans hi)

theorem Bound.neg (h : Bound a k) : Bound (-a) k := fun i hi => by simp [h i hi]

theorem Bound.tighten {i : Fin m} (h : Bound a (i.val+1)) (hi : a i = 0) : Bound a i.val := by
  intro j hj
  rcases hj.eq_or_lt with he|hl
  · rwa [← Fin.ext he]
  · exact h j hl

def Lead (n : ℕ) (w : Rows m) (S : Face) (v : Vertex) :=
  ∃ (i : Fin m) (a : Coeff m), v = (i.val,decide (0 < a i)) ∧ Cone n w S a ∧
    Bound a (i.val+1) ∧ ∀ c, Cone n w S c → ¬Bound c i.val

theorem make_lead (hv : Valid S) (he : ∃ a, Cone n w S a) : ∃ v, Lead n w S v := by
  have hh : ∃ k, ∃ a, Cone n w S a ∧ Bound a k := by
    obtain ⟨a,ha⟩ := he
    exact ⟨m,a,ha,fun i hi => False.elim (Nat.not_le.mpr i.isLt hi)⟩
  have hb : Nat.find hh ≤ m := by
    obtain ⟨a,ha⟩ := he
    exact Nat.find_min' hh ⟨a,ha,fun i hi => False.elim (Nat.not_le.mpr i.isLt hi)⟩
  obtain ⟨a,ha,hd⟩ := Nat.find_spec hh
  cases hq : Nat.find hh with
  | zero =>
    rw [hq] at hd
    exact False.elim (ha.nonzero hv (funext fun i => hd i (Nat.zero_le _)))
  | succ k =>
    rw [hq] at hd
    refine ⟨_,⟨k,by omega⟩,a,rfl,ha,hd,fun c hc ht => ?_⟩
    exact Nat.find_min hh (show k < Nat.find hh by omega) ⟨c,hc,ht⟩

theorem Lead.range (h : Lead n w S v) : v.1 < m := by
  obtain ⟨i,a,rfl,_⟩ := h
  exact i.isLt

theorem Lead.reverse (h : Lead n w S v) : Lead n w (rev S) (opp v) := by
  obtain ⟨i,a,rfl,ha,hd,hu⟩ := h
  have hn : a i ≠ 0 := fun he => hu a ha (hd.tighten he)
  refine ⟨i,-a,?_,ha.reverse,hd.neg,fun c hc ht => ?_⟩
  · rcases hn.lt_or_gt with he|he
    · simp [opp,he,he.not_gt]
    · simp [opp,he,he.not_gt]
  · have hh := hc.reverse
    rw [rev_rev] at hh
    exact hu _ hh ht.neg

theorem Lead.dim_le (h : Lead n w S v) (g : Lead n w T u) (ht : S ⊆ T) : u.1 ≤ v.1 := by
  obtain ⟨i,a,rfl,ha,hd,_⟩ := h
  obtain ⟨j,c,rfl,_,_,hu⟩ := g
  exact le_of_not_gt fun hl => hu _ (ha.mono ht) (hd.mono hl)

theorem cancel {i : Fin m} (ha : Cone n w S a) (hc : Cone n w S c)
    (hd : Bound a (i.val+1)) (he : Bound c (i.val+1)) (hp : 0 < a i) (hq : c i < 0) :
    ∃ d, Cone n w S d ∧ Bound d i.val := by
  refine ⟨_,ha.combine hc (neg_pos.mpr hq) hp,Bound.tighten (i := i) ?_ ?_⟩
  · intro j hj
    simp [hd j hj,he j hj]
  · ring

theorem Lead.consistent (h : Lead n w S v) (g : Lead n w T u) (ht : S ⊆ T) :
    opp v ≠ u := by
  obtain ⟨i,a,rfl,ha,hd,hu⟩ := h
  obtain ⟨j,c,rfl,hc,he,hv⟩ := g
  intro hh
  have hij : i = j := Fin.ext (congrArg Prod.fst hh)
  subst j
  have hn : a i ≠ 0 := fun heq => hu a ha (hd.tighten heq)
  have hn' : c i ≠ 0 := fun heq => hv c hc (he.tighten heq)
  suffices ∃ d, Cone n w T d ∧ Bound d i.val by
    obtain ⟨d,hf,hg⟩ := this
    exact hv d hf hg
  rcases hn.lt_or_gt with h₁|h₁ <;> rcases hn'.lt_or_gt with h₂|h₂
  · simp [opp,h₁.not_gt,h₂.not_gt] at hh
  · exact cancel hc (ha.mono ht) he hd h₂ h₁
  · exact cancel (ha.mono ht) hc hd he h₁ h₂
  · simp [opp,h₁,h₂] at hh

theorem Lead.unique (h : Lead n w S v) (g : Lead n w S u) : v = u := by
  have he := le_antisymm (g.dim_le h (Subset.refl _)) (h.dim_le g (Subset.refl _))
  have hn := h.consistent g (Subset.refl _)
  rcases v with ⟨i,_|_⟩ <;> rcases u with ⟨j,_|_⟩ <;> simp_all [opp]

end DSA.Join.Tucker
