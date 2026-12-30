/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupSeek
public import DSA.GroupSend

@[expose] public section

namespace DSA.RAM.Grouping
open DSA.Box DSA.Box.Auxiliary DSA.Box.Ordinary Finset
open DSA.Machine DSA.Machine.Tiny DSA.Machine.Tiny.Forest

variable {ι : Type} {X : Instance ι} {τ a b m : ℚ} {A S : Finset ι}
    {k l : ℕ} {f g : ι → ℕ} {D E : ℚ → Prop}

variable [DecidableEq ι] {h : History ι} {rs xs : List ι}

def event (X : Instance ι) (a : ℚ) (i : ι) :=
  if X.start i ≤ a then X.stop i else X.start i

def pivot (X : Instance ι) (a b τ : ℚ) (h : History ι) :=
  if (h.moving.map X.height).sum < τ then (a+b)/2
  else threshold X (event X a) (3*τ/4) h.moving

theorem pivot_spec (hv : Valid X (span a b) A τ k f) (ht : 0 < τ) (hab : a < b)
    (hh : Represents X (span a b) A f h) : Cut X A a b τ (pivot X a b τ h) := by
  have he : event X a = boundary X (span a b) := by
    funext i
    have hc : (∀ t, span a b t → X.start i ≤ t) ↔ X.start i ≤ a :=
      ⟨fun h => h a ⟨le_rfl,hab⟩,fun h _ ht => h.trans ht.1⟩
    simp [event,boundary,hc]
  have hw : (h.moving.map X.height).sum = motion X (span a b) A := by
    rw [← List.sum_toFinset _ hh.nodup,hh.exact_set,motion]
  rw [pivot,hw,he]
  split
  · rename_i hlow
    exact ⟨by linarith,by linarith,by rw [ite_eq_left hlow]⟩
  · rename_i hhigh
    have hl : 3*τ/4 ≤ ∑ i ∈ h.moving.toFinset, X.height i := by
      rw [List.sum_toFinset _ hh.nodup,hw]
      linarith
    obtain ⟨⟨i,hi,hi'⟩,hc⟩ := threshold_spec (boundary X (span a b)) hh.nodup (by linarith) hl
    rw [hh.exact_set] at hi hc
    obtain ⟨⟨s,hs,hs'⟩,⟨t,hu,hu'⟩⟩ := hv.external.straddles (fun _ z => z) hi
    exact ⟨hi'.symm ▸ hs.1.trans_lt hs',hi'.symm ▸ hu'.trans_lt hu.2,
      by rw [ite_eq_right hhigh]; exact hc⟩

def stack (X : Instance ι) (τ : ℚ) (k : ℕ) (f : ι → ℕ) (h : History ι) (rs : List ι) :=
  place X τ k f (h.load X f k τ) rs

variable [Fintype ι]

theorem stack_spec (hv : Valid X (span a b) A τ k f) (ht : 0 < τ) (h1 : τ ≤ 1/1000)
    (hp : X.peak ≤ 1) (hh : ∀ i, X.height i ≤ τ^40)
    (hc : Cut X A a b τ m) (hr : Represents X (span a b) A f h)
    (hn : rs.Nodup) (hd : Disjoint A rs.toFinset)
    (hs : ∑ i ∈ rs.toFinset, X.height i ≤ 7*τ^2) (hit : ∀ i ∈ rs, X.Active i m) :
    let t := stack X τ k f h rs
    Applied X (span a b) A rs.toFinset τ k f {m} t.count t.row := by
  have he : ∃ t, span a b t := ⟨m,hc.1.le,hc.2.1⟩
  have hw : h.load X f k τ = reserve X (span a b) A τ k f := hr.load he
  let t := stack X τ k f h rs
  have hu : Placed X τ k f (reserve X (span a b) A τ k f) rs.toFinset t := by
    unfold t stack
    rw [hw]
    apply place_spec f ht h1 _ _ hh hn
    · intro j hj
      rw [reserve,ite_eq_left hj]
      exact min_le_left _ _
    · intro j hj
      rw [reserve,ite_eq_right (not_lt.mpr hj)]
  obtain ⟨g,hg,_,hg'⟩ := inserted_with_variation (M := {m}) hv ht h1 he hp hd hs
    (fun _ hc' => (hc.remaining hv ht h1 hc').1)
    (fun i hi => ⟨m,mem_singleton_self _,hit _ (List.mem_toFinset.mp hi)⟩) hu.ext
  have eq : g = t.row := by
    funext i
    by_cases hi : i ∈ A
    · exact (hg.old _ hi).trans (hu.kept _ (disjoint_left.mp hd hi)).symm
    · exact hg' i hi
  rw [eq] at hg
  exact hg

theorem row_limit (hp : X.peak ≤ 1) (h1 : τ ≤ 1/1000) (hd : ∃ t, span a b t)
    (hk : k*τ^18 ≤ 2) (hs : Applied X (span a b) A S τ k f {m} l g) :
    l*τ^18 ≤ 2 := by
  rcases hs.grows.eq_or_lt with rfl|hl
  · exact hk
  obtain ⟨t,ht⟩ := hd
  linarith [hs.price hl,persist_le hp A ht]

end DSA.RAM.Grouping
