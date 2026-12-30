/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeMain
public import DSA.ChangeContacts
public import DSA.ChangeProfile

@[expose] public section

/-!
# Three groups at a time imply the two-slot condition with bound nineteen
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {X : Instance ι} {y : ι → ℝ} {S A : Finset ι}
    {w v : ι → ι → ℝ} {B H : ℝ} {i j : ι}


theorem monochrome {x z : ℚ} (hs : Single X y A S 2)
    (hx : ∀ i ∈ A, ∀ j ∈ A, X.Active i x → X.Active j x → bit S i = bit S j)
    (hz : ∀ i ∈ A, ∀ j ∈ A, X.Active i z → X.Active j z → bit S i = bit S j)
    (hv : ∀ i ∈ A, Visible X x z i) : Budget X y A (change S) 3 := by
  by_cases hn : ∀ i ∈ A, ∀ j ∈ A, bit S i = bit S j
  · exact Potential.budget ⟨fun _ => 0,fun _ _ => ⟨le_rfl,by norm_num⟩,
      fun i hi j hj _ => by simp [change,hn i hi j hj]⟩
  push Not at hn
  obtain ⟨i,hi,j,hj,hij⟩ := hn
  have ha : ∃ a ∈ A, ∃ d ∈ A, X.Active a x ∧ X.Active d z ∧ bit S a ≠ bit S d := by
    rcases hv _ hi with hi'|hi' <;> rcases hv _ hj with hj'|hj'
    · exact False.elim (hij (hx _ hi _ hj hi' hj'))
    · exact ⟨i,hi,j,hj,hi',hj',hij⟩
    · exact ⟨j,hj,i,hi,hj',hi',hij.symm⟩
    · exact False.elim (hij (hz _ hi _ hj hi' hj'))
  obtain ⟨a,ha,d,hd,ha',hd',hne⟩ := ha
  have h : Core X A S x z (bit S a) := by
    intro k hk
    rcases hv _ hk with hu|hu
    · exact ⟨fun _ => hu,fun hn => False.elim (hn (hx _ hk _ ha hu ha'))⟩
    · exact ⟨fun he => False.elim (hne (he.symm.trans (hz _ hk _ hd hu hd'))),fun _ => hu⟩
  exact h.three hs

theorem pieces (f : ι → ℕ) (hm : ∀ i j, y i ≤ y j → f i ≤ f j)
    (hf : ∀ i, f i ≤ 4) (h : ∀ k, Budget X y (A.filter fun i => f i = k) (change S) 3) :
    Budget X y A (change S) 19 := by
  let z := fun k => (h k).potential.z
  have hb (i : ι) (hi : i ∈ A) : 0 ≤ z (f i) i ∧ z (f i) i ≤ 3 :=
    (h (f i)).potential.bound i (mem_filter.mpr ⟨hi,rfl⟩)
  refine Potential.budget ⟨fun i => 4*(f i:ℝ) + z (f i) i,?_,?_⟩
  · intro i hi
    have hh : (f i:ℝ) ≤ 4 := by exact_mod_cast hf i
    exact ⟨add_nonneg (by positivity) (hb _ hi).1,by linarith [(hb _ hi).2]⟩
  · intro i hi j hj ha
    rcases (hm _ _ ha.2.le).eq_or_lt with he|hl
    · rw [he,add_assoc]
      exact add_le_add_right ((h (f j)).potential.arc i (mem_filter.mpr ⟨hi,he⟩)
        j (mem_filter.mpr ⟨hj,rfl⟩) ha) _
    · have hh : (f i:ℝ)+1 ≤ f j := by exact_mod_cast hl
      linarith [(hb _ hi).2,(hb _ hj).1,change_one S i j]

theorem threegroups (hy : X.Fits y H) (h : Single X y A S 2) :
    Double X y A (change S) 19 := by
  intro x z _
  obtain ⟨p⟩ := profile hy h x
  obtain ⟨q⟩ := profile hy h z
  apply pieces (fun i => p.z i+q.z i)
    (fun i j he => Nat.add_le_add (p.mono i j he) (q.mono i j he))
    (fun i => Nat.add_le_add (p.bound i) (q.bound i))
  intro k
  let K := (view X A x z).filter fun i => p.z i + q.z i = k
  have hk : K ⊆ A := (filter_subset _ _).trans (filter_subset _ _)
  have he (i : ι) (hi : i ∈ K) (j : ι) (hj : j ∈ K) : p.z i = p.z j ∧ q.z i = q.z j :=
    p.combine q ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  exact monochrome (x := x) (z := z) (h.subset hk)
    (fun i hi j hj ha hb => p.constant (hk hi) (hk hj) ha hb (he i hi j hj).1)
    (fun i hi j hj ha hb => q.constant (hk hi) (hk hj) ha hb (he i hi j hj).2)
    (fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).2)

theorem Scale.threegroups [Fintype ι] {p : Params} {s : ℕ} {q : Scale p s 19}
    (hy : X.Fits y H) (hH : 1 ≤ H) (h : ∀ r, Single X y (q.items X y r) (small p X) 2) :
    benchmark p X ≤ (1+p.a)*H :=
  twoslots (q := q) hy hH (fun r => Change.threegroups hy (h r))

end
end DSA.Batch.Change
