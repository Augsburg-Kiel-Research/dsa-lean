/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinReduction

@[expose] public section

/-!
# One unit at a time

At an intermediate stage each original object retains one
block and some unjoined units. Position zero is the block.
A step absorbs position one of the chosen queue, preserving
every other position up to a change in index.
-/
namespace DSA.Join.Units
open Finset Copies
open scoped Classical

variable {ι κ : Type}

abbrev Item (tag : ι → κ) (e : κ → ℕ) := Σ i : ι, Fin (e (tag i)+1)

def size (u : ι → ℕ) (tag : ι → κ) (e : κ → ℕ) (j : Item tag e) :=
  if j.2.val = 0 then u j.1 - e (tag j.1) else 1

structure Plan (X : Instance ι) (u : ι → ℕ) (tag : ι → κ) (init : κ → ℕ) (S : ℕ) : Prop where
  integral : X.Integral u
  compatible : Queue.Compatible X tag
  start : ∀ i, 0 < init (tag i) → u i = init (tag i)+1
  bound : ∀ r, init r < S
  used : ∀ r, 0 < init r → ∃ i, tag i = r

variable {X : Instance ι} {u : ι → ℕ} {tag : ι → κ} {init e g : κ → ℕ} {S : ℕ} {q : κ}

theorem Plan.height (h : Plan X u tag init S) (he : e ≤ init) (i : ι) : e (tag i) < u i := by
  apply lt_of_le_of_lt (he _)
  rcases Nat.eq_zero_or_pos (init (tag i)) with hi | hi
  · rw [hi]
    have hh := X.pos i
    rw [h.integral] at hh
    exact_mod_cast hh
  · rw [h.start _ hi]
    exact Nat.lt_succ_self _

def Plan.atState (h : Plan X u tag init S) (he : e ≤ init) : Instance (Item tag e) where
  start j := X.start j.1
  stop j := X.stop j.1
  height j := size u tag e j
  valid j := X.valid _
  pos j := by
    apply Nat.cast_pos.mpr
    unfold size
    split
    · exact Nat.sub_pos_of_lt (h.height he j.1)
    · exact Nat.one_pos

def selected (tag : ι → κ) (g : κ → ℕ) (q : κ) (i : Item tag g) :=
  tag i.1 = q ∧ i.2.val = 0

noncomputable def parent (hs : Step e g q) (tag : ι → κ) (j : Item tag e) : Item tag g :=
  ⟨j.1,⟨if tag j.1 = q then j.2.val - 1 else j.2.val,by
    obtain ⟨i,k⟩ := j
    change (if tag i = q then k.val-1 else k.val) < g (tag i) + 1
    have hu := k.isLt
    split
    · rename_i hi
      have hp : e (tag i) = g (tag i)+1 := by rw [hi,hs.drop]
      omega
    · rename_i hi
      rwa [← hs.rest _ hi]⟩⟩

variable [Fintype ι]

theorem pair (h : Plan X u tag init S) (he : e ≤ init) (hs : Step e g q)
    (j : Item tag g) (hj : selected tag g q j) :
    ∃ b c, b ≠ c ∧ fiber (parent hs tag) j = {b,c} ∧
      size u tag e b = 1 ∧ size u tag e c = init q + 1 - e q ∧
      size u tag g j = init q + 1 - e q + 1 := by
  rcases j with ⟨i,v⟩
  obtain ⟨hi,hv⟩ := hj
  change tag i = q at hi
  change v.val = 0 at hv
  subst q
  have hp := hs.drop
  have hu : e (tag i) ≤ init (tag i) := he (tag i)
  have hh := h.start i ((show 0 < e (tag i) by omega).trans_le hu)
  let b : Item tag e := ⟨i,⟨1,by omega⟩⟩
  let c : Item tag e := ⟨i,⟨0,by omega⟩⟩
  refine ⟨b,c,?_,?_,by simp [size,b],by simp [size,c,hh],?_⟩
  · intro hn
    have := congrArg (fun x : Item tag e => x.2.val) hn
    exact (by decide : (1:ℕ) ≠ 0) this
  · ext ⟨k,w⟩
    rw [mem_fiber,mem_insert,mem_singleton]
    constructor
    · intro hr
      have hh' : k = i := congrArg Sigma.fst hr
      subst k
      have hw : w.val-1 = v.val := by
        simpa [parent] using congrArg (fun x : Item tag g => x.2.val) hr
      rcases (show w.val = 1 ∨ w.val = 0 by omega) with hw|hw
      · exact Or.inl (congrArg (Sigma.mk i) (Fin.ext hw))
      · exact Or.inr (congrArg (Sigma.mk i) (Fin.ext hw))
    · rintro (he'|he') <;> rw [he'] <;> apply congrArg (Sigma.mk i) <;>
        apply Fin.ext <;> simp [b,c,hv]
  · simp only [size,hv,ite_true,hh]
    rw [hp] at hu ⊢
    exact (show ∀ x y : ℕ, y+1 ≤ x → x+1-y=x+1-(y+1)+1 by intros; omega) _ _ hu

theorem single (hs : Step e g q) (j : Item tag g) (hj : ¬ selected tag g q j) (u : ι → ℕ) :
    ∃ b, fiber (parent hs tag) j = {b} ∧ size u tag e b = size u tag g j := by
  rcases j with ⟨i,v⟩
  change ¬ (tag i = q ∧ v.val = 0) at hj
  let b : Item tag e := ⟨i,⟨if tag i = q then v.val+1 else v.val,by
    have hv := v.isLt
    split
    · rename_i hi
      have hp : e (tag i) = g (tag i)+1 := by rw [hi,hs.drop]
      omega
    · rename_i hi
      rwa [hs.rest _ hi]⟩⟩
  refine ⟨b,?_,?_⟩
  · ext ⟨k,w⟩
    rw [mem_fiber,mem_singleton]
    constructor
    · intro hr
      have hh' : k = i := congrArg Sigma.fst hr
      subst k
      have hw := congrArg (fun x : Item tag g => x.2.val) hr
      apply congrArg (Sigma.mk i)
      apply Fin.ext
      by_cases hi : tag i = q
      · simp [parent,hi] at hw ⊢
        have hn : v.val ≠ 0 := fun h => hj ⟨hi,h⟩
        exact (show ∀ x y : ℕ, x-1=y → y ≠ 0 → x=y+1 by intros; omega) _ _ hw hn
      · simpa [parent,b,hi] using hw
    · intro hh
      rw [hh]
      apply congrArg (Sigma.mk i)
      apply Fin.ext
      by_cases hi : tag i = q <;> simp [b,hi]
  · by_cases hi : tag i = q
    · simp [size,b,hi,show v.val ≠ 0 from fun h => hj ⟨hi,h⟩]
    · simp [size,b,hi,hs.rest _ hi]

end DSA.Join.Units
