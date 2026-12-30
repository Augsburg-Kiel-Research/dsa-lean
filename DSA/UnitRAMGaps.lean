/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.UnitRAMNode

@[expose] public section

/-!
# Bounded scans over child gaps

Identify a gap by the number of marks at or below the start slot.
There are at most one more such indices than marks, whether or not
a bucket is empty. The certificate records every nonempty node.
-/
namespace DSA.Box.Fast
open Finset Algorithm
variable {ι : Type} {X : Instance ι} {b s m n d R : ℕ} {u : ℚ} {ms : List ℚ}
    {xs ys zs : List ι}

theorem key_mono {t : ℚ} (h : u ≤ t) (ms : List ℚ) :
    (key ms u).Sublist (key ms t) := by
  have he : (key ms t).filter (fun m => decide (m ≤ u)) = key ms u := by
    unfold key
    rw [List.filter_filter]
    apply List.filter_congr
    intro m _
    by_cases hm : m ≤ u
    · simp [hm,hm.trans h]
    · simp [hm]
  exact he ▸ List.filter_sublist

theorem same_gap {t : ℚ} (h : (key ms u).length = (key ms t).length) :
    key ms u = key ms t := by
  rcases le_total u t with hh|hh
  · exact (key_mono hh _).eq_of_length h
  · exact ((key_mono hh _).eq_of_length h.symm).symm

structure Visit where
  jobs : ℕ
  old : ℕ
  marks : ℕ
  residual : ℕ

def Visit.Good (R M : ℕ) (v : Visit) :=
  0 < v.jobs ∧ v.old ≤ M ∧ v.marks ≤ 1+4*R ∧ v.residual ≤ capacity R ∧
    v.residual ≤ v.jobs

structure Plan (ι : Type) where
  out : Output ι
  visits : List Visit

def mass (vs : List Visit) := (vs.map Visit.jobs).sum

variable [DecidableEq ι] {A : Finset ι} {c : ι → ℕ}
variable {M : ℕ} {a e : Plan ι}

structure Safe (X : Instance ι) (b s R M d : ℕ) (A : Finset ι) (c : ι → ℕ)
    (xs : List ι) (p : Plan ι) : Prop where
  valid : Works X b s R A c xs p.out
  rows : ∀ i ∈ A ∪ p.out.1.residual.toFinset, p.out.2 i < M + 3*R
  work : mass p.visits ≤ d*xs.length
  good : ∀ v ∈ p.visits, Visit.Good R M v

def blank (c : ι → ℕ) : Plan ι := ⟨Algorithm.empty c,[]⟩

theorem blank_spec (hc : Low X R A c) (hA : A.card ≤ M) :
    Safe X b s R M d A c [] (blank c) := by
  refine ⟨empty_spec hc,?_,by simp [blank,mass],by simp [blank]⟩
  intro i hi
  have hi' : i ∈ A := by simpa [blank,Algorithm.empty] using hi
  have h := hc.bound i hi' (X.start i) (X.active_start i)
  have he : (here X A (X.start i)).card ≤ A.card := card_filter_le _ _
  change c i < _
  omega

def merge (A : Finset ι) (a e : Plan ι) : Plan ι :=
  ⟨sibling A a.out e.out,a.visits ++ e.visits⟩

theorem merge_spec (ha : Safe X b s R M d A c ys a) (he : Safe X b s R M d A c zs e)
    (hp : (ys ++ zs).Perm xs) (hd : ∀ i ∈ ys, ∀ j ∈ zs, ¬ X.Meet i j) :
    Safe X b s R M d A c xs (merge A a e) := by
  refine ⟨sibling_spec ha.valid he.valid hp hd,?_,?_,?_⟩
  · intro i hi
    simp only [merge,sibling,Cohort.join,List.toFinset_append] at hi
    change combineRows _ _ _ _ i < _
    dsimp only [combineRows]
    split
    · exact ha.rows _ (by assumption)
    · apply he.rows
      simp only [mem_union] at *
      tauto
  · have hh : mass (merge A a e).visits = mass a.visits + mass e.visits := by
      simp [merge,mass]
    rw [hh,← hp.length_eq,List.length_append,mul_add]
    exact Nat.add_le_add ha.work he.work
  · intro v hv
    exact (List.mem_append.mp hv).elim (ha.good _) (he.good _)

def bucket (X : Instance ι) (ms : List ℚ) (k : ℕ) (i : ι) : Bool :=
  decide ((key ms (X.start i)).length = k)

def collect (X : Instance ι) (A : Finset ι) (c : ι → ℕ) (ms : List ℚ)
    (solve : List ι → Plan ι) : ℕ → List ι → Plan ι
  | 0, _ => blank c
  | k+1, xs =>
    let p := bucket X ms k
    merge A (solve (xs.filter p)) (collect X A c ms solve k (xs.filter (fun i => !p i)))

theorem collect_spec {solve : List ι → Plan ι} (hc : Low X R A c) (hA : A.card ≤ M)
    (hk : ∀ i ∈ xs, ∀ t, X.Active i t → key ms t = key ms (X.start i))
    (hsolve : ∀ ys, ys.Sublist xs → (∃ k, ∀ i ∈ ys, key ms (X.start i) = k) →
      Safe X b s R M d A c ys (solve ys)) :
    Safe X b s R M d A c xs (collect X A c ms solve (ms.length+1) xs) := by
  suffices hh : ∀ n ys, ys.Sublist xs → (∀ i ∈ ys, (key ms (X.start i)).length < n) →
      Safe X b s R M d A c ys (collect X A c ms solve n ys) from
    hh _ _ (List.Sublist.refl _) (fun i _ => Nat.lt_succ_of_le (List.length_filter_le _ _))
  intro n
  induction n with
  | zero =>
    intro ys _ hn
    have hz : ys = [] := by
      by_contra h
      obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil ys h
      exact Nat.not_lt_zero _ (hn j hj)
    rw [hz,collect]
    exact blank_spec hc hA
  | succ n ih =>
    intro ys hy hn
    let p := bucket X ms n
    let left := ys.filter p
    let right := ys.filter fun i => !p i
    have h₁ (i : ι) (hi : i ∈ left) : (key ms (X.start i)).length = n :=
      of_decide_eq_true (List.mem_filter.mp hi).2
    have h₂ (i : ι) (hi : i ∈ right) : (key ms (X.start i)).length < n := by
      have hh := hn i (List.mem_filter.mp hi).1
      have he := (List.mem_filter.mp hi).2
      simp [p,bucket] at he
      omega
    have ha := hsolve left (List.filter_sublist.trans hy) (by
      by_cases h : left = []
      · exact ⟨[],by simp [h]⟩
      obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil left h
      exact ⟨_,fun i hi => same_gap ((h₁ i hi).trans (h₁ j hj).symm)⟩)
    have he := ih right (List.filter_sublist.trans hy) h₂
    rw [collect]
    apply merge_spec ha he (List.filter_append_perm p _)
    intro i hi j hj hm
    obtain ⟨t,hit,hjt⟩ := X.meet_iff.mp hm
    have hij := (hk j (hy.subset (List.mem_filter.mp hj).1) t hjt).symm.trans
      (hk i (hy.subset (List.mem_filter.mp hi).1) t hit)
    exact (h₂ j hj).ne ((congrArg List.length hij).trans (h₁ i hi))

end DSA.Box.Fast
