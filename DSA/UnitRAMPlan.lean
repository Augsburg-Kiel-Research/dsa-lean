/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.UnitRAMGaps
public import Mathlib.Data.Nat.Size

@[expose] public section

/-!
# Logarithmic depth with bounded inherited data

At a fixed depth a request is processed at most once. The proof
charges the actual nonempty nodes, including a node whose only
survivors lie in one gap. No input peak enters the row bound.
-/
namespace DSA.Box.Fast
open Finset Algorithm
variable {ι : Type} {X : Instance ι} {b s m n d R : ℕ} {u : ℚ} {ms : List ℚ}
    {xs ys zs : List ι}
variable [DecidableEq ι] {A : Finset ι} {c : ι → ℕ}
variable {M : ℕ} {a e : Plan ι}

def top (xs : List ι) (A : Finset ι) (p : Node ι) (q : Plan ι) : Plan ι :=
  ⟨(p.group.join q.out.1,q.out.2),
    ⟨xs.length,A.card,p.marks.length,p.group.residual.length⟩ :: q.visits⟩

def run (X : Instance ι) (b s : ℕ) : ℕ → Finset ι → (ι → ℕ) → List ι → Plan ι
  | 0, _, c, _ | _, _, c, [] => blank c
  | d+1, A, c, j::ys =>
    let xs := j::ys
    let p := split X b s A c xs
    let solve := run X b s d p.carry p.color
    let q := collect X p.carry p.color p.marks solve (p.marks.length+1) p.rest
    top xs A p q

theorem top_spec (hne : 0 < xs.length) (hA : A.card ≤ M)
    (hp : SplitSpec X b s R A c xs (split X b s A c xs))
    (hq : let p := split X b s A c xs; Safe X b s R M d p.carry p.color p.rest a) :
    Safe X b s R M (d+1) A c xs (top xs A (split X b s A c xs) a) := by
  let p := split X b s A c xs
  change Safe X b s R M d p.carry p.color p.rest a at hq
  have he : A ∪ (p.group.join a.out.1).residual.toFinset =
      p.carry ∪ a.out.1.residual.toFinset := by
    rw [Cohort.join,List.toFinset_append,← Finset.union_assoc];rfl
  have hsmall : p.group.residual.length ≤ xs.length := by
    have hh := hp.correct.perm.length_eq
    rw [List.length_append] at hh
    exact (Nat.le.intro hh).trans (List.length_filter_le _ _)
  have hr : p.rest.length ≤ xs.length := List.length_filter_le _ _
  refine ⟨⟨hp.correct.join hq.valid.1 (List.filter_append_perm _ xs),?_,?_⟩,?_,?_,?_⟩
  · rw [show (top xs A (split X b s A c xs) a).out.1 = p.group.join a.out.1 by rfl,he]
    exact hq.valid.2.1
  · intro i hi
    have hi' : i ∈ p.carry := mem_union_left _ hi
    exact (hq.valid.2.2 i hi').trans (hp.agrees i hi)
  · intro i hi
    apply hq.rows
    rw [← he]
    exact hi
  · change xs.length + mass a.visits ≤ _
    rw [Nat.succ_mul,add_comm]
    exact Nat.add_le_add_right (hq.work.trans (Nat.mul_le_mul_left _ hr)) _
  · intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact ⟨hne,hA,hp.count,hp.short,hsmall⟩
    · exact hq.good _ hv

theorem run_spec (hb : 0 < b) (hs : 0 < s) (hR : R = budget (b*s*s))
    (h : Invariant X R A c xs) (hl : xs.length < 2^d)
    (hM : A.card + d*capacity R ≤ M) :
    Safe X b s R M d A c xs (run X b s d A c xs) := by
  have hA : A.card ≤ M := by omega
  induction d generalizing A c xs with
  | zero =>
    have he : xs = [] := by simpa using hl
    have hc := h.rows
    rw [he,run]
    exact blank_spec hc hA
  | succ d ih =>
    cases xs with
    | nil =>
      exact blank_spec h.rows hA
    | cons j ys =>
      let xs := j::ys
      let p := split X b s A c xs
      have hp := split_spec hb hs hR h
      have hcap : p.carry.card ≤ A.card + capacity R := hp.inherits
      have hM' : p.carry.card + d*capacity R ≤ M := by
        rw [Nat.succ_mul] at hM
        omega
      have hA' : p.carry.card ≤ M := by omega
      rw [run]
      apply top_spec (by simp) hA hp
      apply collect_spec hp.low hA' hp.key_eq
      intro zs hz hk
      obtain ⟨h',hl'⟩ := hp.next zs ⟨hz,hk⟩
      rw [pow_succ] at hl
      apply ih h' (by omega) hM' hA'

def width (b s n : ℕ) := n.size * capacity (budget (b*s*s))
def assign (X : Instance ι) (b s : ℕ) (xs : List ι) :=
  run X b s xs.length.size ∅ (fun _ => 0) ((byStart X).sort xs)

theorem assign_spec (X : Instance ι) (hb : 0 < b) (hs : 0 < s) (xs : List ι) :
    Safe X b s (budget (b*s*s)) (width b s xs.length) xs.length.size
      ∅ (fun _ => 0) xs (assign X b s xs) := by
  have hi : Invariant X (budget (b*s*s)) ∅ (fun _ => 0) ((byStart X).sort xs) :=
    ⟨arrivals X xs,⟨by simp,by simp⟩,by simp,by simp [changing,touching]⟩
  have hp := (byStart X).perm xs
  have hr := run_spec (d:=xs.length.size) (M:=width b s xs.length) hb hs rfl hi
    (by rw [hp.length_eq];exact Nat.lt_size_self _) (by simp [width])
  obtain ⟨⟨hg,hc,he⟩,hrows,hw,hgood⟩ := hr
  rw [hp.length_eq] at hw
  refine ⟨⟨⟨hg.perm.trans hp,hg.sized,?_⟩,hc,he⟩,hrows,hw,hgood⟩
  intro t
  rw [← units_perm _ hp]
  exact hg.load t

end DSA.Box.Fast
