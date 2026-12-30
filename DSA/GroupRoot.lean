/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupRun
public import DSA.SweepTinySolver

@[expose] public section

namespace DSA.RAM.Grouping
open DSA.Box DSA.Box.Auxiliary DSA.Box.Ordinary Finset
open DSA.Machine DSA.Machine.Tiny DSA.Machine.Tiny.Forest

variable {ι : Type} {X : Instance ι} {τ a b m : ℚ} {A S : Finset ι}
    {k l : ℕ} {f g : ι → ℕ} {D E : ℚ → Prop}

open DSA.Machine.Boxing.Outer (Answer combine)
variable [DecidableEq ι] {r : ℕ} {tag : ι ↪ ℕ}

variable [Fintype ι] {xs : List ι} {N : ℕ}

def root (xs : List ι) (N : ℕ) : Call ι :=
  ⟨0,N+1,0,fun _ => 0,⟨[],fun _ => 0⟩,xs⟩

def depthBound (N : ℕ) := 2*(N+1).size

def compute (X : Instance ι) (tag : ι ↪ ℕ) (τ : ℚ) (xs : List ι) (N : ℕ) :=
  run X tag τ (depthBound N) (root xs N)

theorem ready_root (u : Assumptions X τ) (hn : xs.Nodup)
    (ht : ∀ i, 0 ≤ X.start i ∧ X.stop i ≤ N) :
    Ready X τ (depthBound N) ∅ (root xs N) := by
  refine ⟨by simp [root];positivity,hn,by simp,?_,?_,root_valid X _ u.pos,by simp [root],?_⟩
  · intro i _ t ha
    exact ⟨(ht i).1.trans ha.1,ha.2.trans_le ((ht i).2.trans (by simp [root]))⟩
  · refine ⟨by simp [root],?_,fun j => ?_⟩
    · ext i
      rw [mem_changing,mem_touching]
      simp [root]
    · have hp : persistent X (root xs N).domain ∅ = ∅ := by
        ext i
        rw [mem_persistent]
        simp
      rw [hp]
      simp [root,added]
  · have hw : (N:ℚ)+1 < 2^(N+1).size := by exact_mod_cast Nat.lt_size_self (N+1)
    unfold Levels
    apply lt_of_lt_of_le (by simpa [root] using hw :
      (root xs N).hi - (root xs N).lo < 2^(N+1).size)
    apply pow_le_pow_right₀ (by decide)
    unfold depthBound
    split <;> omega

/-- At each recursive depth an unassigned label costs two slots and
a moving inherited label costs one. The total is at most twice the
input length. A row is represented by one persistent total even if
many old labels are active throughout the child range. -/
theorem compute_spec (tag : ι ↪ ℕ) (u : Assumptions X τ) (hn : xs.Nodup)
    (hx : ∀ i, i ∈ xs) (ht : ∀ i, 0 ≤ X.start i ∧ X.stop i ≤ N) :
    let z := compute X tag τ xs N
    z.records ≤ 4*(N+1).size*xs.length ∧ (z.widest:ℚ)*τ^18 ≤ 2 ∧
    ∃ (rs : List ι) (gs : List (List ι)) (r : ι → ℕ) (n : ℚ → ℕ),
      z.out = answer X tag rs gs r ∧ rs.Nodup ∧ (∀ s ∈ gs,s.Sublist xs) ∧
      Family X τ univ rs.toFinset (labels gs) ∧ Root X τ rs.toFinset r n := by
  obtain ⟨h,hc,hw⟩ := run_spec tag u (ready_root u hn ht)
  refine ⟨hc.trans ?_,hw,?_⟩
  · simp only [depthBound,Call.size,root,List.length_nil,add_zero]
    exact le_of_eq (by ring)
  · have hall := Solved.widen h (root_valid X (fun _ => True) u.pos) (fun _ _ => trivial)
    obtain ⟨rs,gs,r,n,hout,hr,hg,hf,hs⟩ := hall
    have he : xs.toFinset = univ := by ext; simp [hx]
    exact ⟨rs,gs,r,n,hout,hr,hg,by simpa only [root,he] using hf,by simpa [Root,root] using hs⟩

theorem compression (tag : ι ↪ ℕ) (u : Assumptions X τ) (hn : xs.Nodup)
    (hx : ∀ i, i ∈ xs) (ht : ∀ i, 0 ≤ X.start i ∧ X.stop i ≤ N) :
    let z := compute X tag τ xs N
    ∃ (rs : List ι) (gs : List (List ι)) (r : ι → ℕ)
      (P : Ordinary.Plan X τ univ rs.toFinset (labels gs)),
      z.out = answer X tag rs gs r ∧
      Compressed X τ univ (Box.combine (P.boxes u.pos) (intervals X rs.toFinset r u.pos)) := by
  obtain ⟨_,_,rs,gs,r,n,ho,_,_,hf,hs⟩ := compute_spec tag u hn hx ht
  exact ⟨rs,gs,r,Stacking.layout tag hf u.pos u.tiny,ho,
    computed u.pos u.small u.peak u.tiny _ hs⟩

end DSA.RAM.Grouping
