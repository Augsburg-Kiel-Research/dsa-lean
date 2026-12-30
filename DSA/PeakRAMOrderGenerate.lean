/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMOrderHeader

@[expose] public section

namespace DSA.RAM.Peak.Order
open Exact Exact.Term Block
open scoped DSA.RAM.Block

variable {B D n : ℕ} {S : Sheet n}

def params := branch .equal param (.lit 0) .skip (beginParams ▷ addCounts ▷ endParams)
def target (D : ℕ) := if D = 0 then zeroHeader else header D
def paramCost (D : ℕ) := 1+(startCost+(countsCost D+(1+multCost 40)))
def blank : Mem := fun _ => 0

def Generated (B : ℕ) (S : Sheet n) (c : Cmd) (D : ℕ) : Prop :=
  ∃ t, Runs B S.data c blank t (paramCost D) ∧ Config (target D) t ∧ Bounded (target D) B

theorem skipped (B : ℕ) (S : Sheet n) : Generated B S .skip 0 :=
  ⟨_,(Runs.skip _ _ _).weaken (Nat.zero_le _),⟨rfl,rfl,rfl⟩,
    Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

theorem generated (hp : precision S.p = D) (hb : 2^(D^6) ≤ B) :
    Generated B S params D := by
  have hh := (param_term (B := B) (S := S) (m := blank)).equal (lit 0)
  by_cases hz : S.p = 0
  · have hd : D = 0 := by rw [← hp,hz,precision,mul_zero]
    rw [hd]
    have ht := hh.use (d := beginParams ▷ addCounts ▷ endParams) hz (Runs.skip B S.data blank)
    exact ⟨blank,ht.weaken (by unfold paramCost;omega),⟨rfl,rfl,rfl⟩,
      Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  have hd : 1024 ≤ D := hp ▸ large (Nat.pos_of_ne_zero hz)
  obtain ⟨ht,_,hs,_,_,_,_,hd',hc⟩ := scale_bound hd hb
  obtain ⟨u,hu,hu'⟩ := begin_run blank hd hb hp
  obtain ⟨v,hv,hv'⟩ := counts_run S.data hu' hs (by omega)
  obtain ⟨w,hw,hw'⟩ := end_run S.data hv' hd hb
  have hg := hu.seq (hv.seq hw)
  unfold Generated
  rw [target,ite_eq_right (by omega)]
  exact ⟨_,hh.miss hz hg,hw',by change D ≤ B;omega,ht,hc⟩

theorem config_after {u t : Mem} {a : Header} (h : Config a u) (hp : ∀ i < 96, t i = u i) :
    Config a t := ⟨(hp _ (by decide)).trans h.1,(hp _ (by decide)).trans h.2.1,
      (hp _ (by decide)).trans h.2.2⟩

theorem param_cost (D : ℕ) : paramCost D ≤ 2000*(D+1) := by
  unfold paramCost startCost multCost countsCost
  omega

end DSA.RAM.Peak.Order
