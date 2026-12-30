/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinUnits

@[expose] public section

/-!
# The local integer operation

Only the designated blocks of one queue absorb a unit. The
remaining units, including those of the selected objects, are
singleton fibers in this operation.
-/
namespace DSA.Join.Units
open Finset Copies
open scoped Classical

variable {ι κ τ : Type} [Fintype ι]

structure Operation (X : Instance ι) (Y : Instance τ) (f : ι → τ) (P : τ → Prop)
    (r : ℕ) : Prop where
  integral : ∃ w, X.Integral w
  formed : Formed X Y f
  length : 2 ≤ r
  nonempty : ∃ i, P i
  ordered : ∀ i j, P i → P j → Y.start i < Y.start j → Y.stop i ≤ Y.stop j
  pairs : ∀ i, P i → ∃ b c, b ≠ c ∧ fiber f i = {b,c} ∧
    X.height b = 1 ∧ X.height c = (r-1:ℕ) ∧ Y.height i = r
  others : ∀ i, ¬ P i → (fiber f i).card = 1

variable {X : Instance ι} {u : ι → ℕ} {tag : ι → κ} {init e g : κ → ℕ} {S : ℕ} {q : κ}

theorem Plan.operation (h : Plan X u tag init S) (he : e ≤ init) (hs : Step e g q) :
    ∃ r ≤ S, Operation (h.atState he) (h.atState (hs.le.trans he)) (parent hs tag)
      (selected tag g q) r := by
  let r := init q + 1 - e q + 1
  have hh : e q ≤ init q := he q
  have hb := h.bound q
  have hp := hs.drop
  have hu : 0 < init q := by omega
  have hm : r-1 = init q + 1 - e q := rfl
  refine ⟨r,by unfold r; omega,⟨size u tag e,fun _ => rfl⟩,
    ⟨fun _ => rfl,fun _ => rfl,?_⟩,by unfold r; omega,?_,?_,?_,?_⟩
  · intro j
    by_cases hj : selected tag g q j
    · obtain ⟨b,c,hn,hf,hb,hc,hd⟩ := pair h he hs j hj
      change ↑(size u tag g j) = ∑ k ∈ _, (size u tag e k:ℚ)
      rw [hf,sum_pair hn,hb,hc,hd]
      push_cast
      exact add_comm _ _
    · obtain ⟨b,hb,hc⟩ := single hs j hj u
      rw [hb,sum_singleton]
      exact congrArg Nat.cast hc.symm
  · obtain ⟨i,hi⟩ := h.used q hu
    exact ⟨⟨i,⟨0,Nat.succ_pos _⟩⟩,hi,rfl⟩
  · intro i j hi hj
    exact (h.compatible i.1 j.1 (hi.1.trans hj.1.symm)).2
  · intro j hj
    obtain ⟨b,c,hn,hf,hb',hc,hd⟩ := pair h he hs j hj
    refine ⟨b,c,hn,by ext; simp [hf],?_,?_,congrArg Nat.cast hd⟩
    · change (size u tag e b:ℚ) = 1
      rw [hb',Nat.cast_one]
    · rw [hm]
      exact congrArg Nat.cast hc
  · intro i hi
    obtain ⟨b,hb',_⟩ := single hs i hi u
    rw [hb',card_singleton]

theorem Plan.zero (h : Plan X u tag init S) :
    let hz : (0 : κ → ℕ) ≤ init := fun _ => Nat.zero_le _
    opt (h.atState hz) = opt X ∧ (h.atState hz).peak = X.peak := by
  let hz : (0 : κ → ℕ) ≤ init := fun _ => Nat.zero_le _
  let Y := h.atState hz
  let f (i : ι) : Item tag 0 := ⟨i,⟨0,by simp⟩⟩
  have hh (i : Item tag 0) : Y.height i = X.height i.1 := by
    rw [h.integral]
    simp [Y,atState,size]
  have hi : Function.Injective (@Sigma.fst ι (fun i => Fin ((0:κ → ℕ) (tag i)+1))) := by
    rintro ⟨i,u⟩ ⟨j,v⟩ he
    change i = j at he
    subst j
    exact congrArg (Sigma.mk i) (Subsingleton.elim (α := Fin 1) u v)
  have hg : Formed Y X Sigma.fst := by
    refine ⟨fun _ => rfl,fun _ => rfl,fun i => ?_⟩
    have he : fiber (@Sigma.fst ι (fun i => Fin ((0:κ → ℕ) (tag i)+1))) i = {f i} := by
      ext k
      rw [mem_fiber,mem_singleton]
      exact ⟨fun h => hi (show k.1 = (f i).1 from h),fun h => congrArg Sigma.fst h⟩
    rw [he,sum_singleton,hh]
  refine ⟨le_antisymm hg.monotone ?_,hg.peak.symm⟩
  obtain ⟨y,hy⟩ := opt_feasible Y
  apply opt_le
  refine ⟨fun i => y (f i),hy.nonneg,fun i => hy.bottom _,fun i => ?_,fun i j hn hm => ?_⟩
  · exact (hh (f i)) ▸ hy.top (f i)
  · have hs := hy.sep (f i) (f j) (fun he => hn (congrArg Sigma.fst he)) hm
    rw [hh,hh] at hs
    exact hs

end DSA.Join.Units
