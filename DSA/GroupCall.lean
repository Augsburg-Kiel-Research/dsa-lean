/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohort

@[expose] public section

namespace DSA.RAM.Grouping
open DSA.Box DSA.Box.Auxiliary DSA.Box.Ordinary Finset
open DSA.Machine DSA.Machine.Tiny DSA.Machine.Tiny.Forest

variable {ι : Type} {X : Instance ι} {τ a b m : ℚ} {A S : Finset ι}
    {k l : ℕ} {f g : ι → ℕ} {D E : ℚ → Prop}

open DSA.Machine.Boxing.Outer (Answer combine)
variable [DecidableEq ι] {r : ℕ} {tag : ι ↪ ℕ}


structure Call (ι : Type) where
  lo : ℚ
  hi : ℚ
  count : ℕ
  row : ι → ℕ
  past : History ι
  todo : List ι

def Call.domain (c : Call ι) := span c.lo c.hi
def Call.size (c : Call ι) := 2*c.todo.length + c.past.moving.length

structure Ready (X : Instance ι) (τ : ℚ) (r : ℕ) (A : Finset ι) (c : Call ι) : Prop where
  proper : c.lo < c.hi
  records : c.todo.Nodup
  fresh : Disjoint A c.todo.toFinset
  complete : ∀ i ∈ c.todo, ∀ t, X.Active i t → c.domain t
  tracks : Represents X c.domain A c.row c.past
  valid : Valid X c.domain A τ c.count c.row
  limit : c.count*τ^18 ≤ 2
  depth : Levels r τ (motion X c.domain A) (c.hi-c.lo)

def Correct (X : Instance ι) (tag : ι ↪ ℕ) (τ : ℚ) (A : Finset ι) (c : Call ι) (y : Answer) :=
  Solved X τ tag c.domain A c.count c.row c.todo y

structure Fork (ι : Type) where
  partialOut : Answer
  left : Call ι
  right : Call ι

def Fork.finish (q : Fork ι) (u v : Answer) := combine q.partialOut (combine u v)

def firstSide (X : Instance ι) (m : ℚ) (i : ι) := decide (X.start i < m)

def dispatch (X : Instance ι) (tag : ι ↪ ℕ) (c : Call ι) (m : ℚ)
    (rs : List ι) (gs : List (List ι)) (t : Table ι) (zs : List ι) : Fork ι :=
  let lo := zs.filter (firstSide X m)
  let hi := zs.filter fun i => !firstSide X m i
  ⟨answer X tag rs gs t.row,
    ⟨c.lo,m,t.count,t.row,c.past.send X t.row rs c.lo m,lo⟩,
    ⟨m,c.hi,t.count,t.row,c.past.send X t.row rs m c.hi,hi⟩⟩

def split (X : Instance ι) (tag : ι ↪ ℕ) (τ : ℚ) (c : Call ι) : Fork ι :=
  let m := pivot X c.lo c.hi τ c.past
  let ys := c.todo.filter (active X m)
  let zs := c.todo.filter (fun i => !active X m i)
  let u := splitCohort X tag τ ys
  let t := stack X τ c.count c.row c.past u.1
  dispatch X tag c m u.1 u.2 t zs

def Advances (X : Instance ι) (tag : ι ↪ ℕ) (τ : ℚ) (r : ℕ) (A : Finset ι)
    (c : Call ι) (q : Fork ι) : Prop :=
  ∃ B, Ready X τ r B q.left ∧ Ready X τ r B q.right ∧
    q.left.size + q.right.size ≤ c.size ∧
    ∀ u v, Correct X tag τ B q.left u → Correct X tag τ B q.right v →
      Correct X tag τ A c (q.finish u v)

structure Assumptions (X : Instance ι) [Fintype ι] (τ : ℚ) : Prop where
  pos : 0 < τ
  small : τ ≤ 1/1000
  peak : X.peak ≤ 1
  tiny : ∀ i, X.height i ≤ τ^40
  wide : ∀ i, X.start i + 1 ≤ X.stop i

variable {c : Call ι} {rs ys zs : List ι} {gs : List (List ι)} {t : Table ι}

theorem left_complete (h : Ready X τ (r+1) A c) (hz : zs.Sublist c.todo)
    (hn : ∀ i ∈ zs, ¬X.Active i m) :
    ∀ i ∈ zs.filter (firstSide X m), ∀ s, X.Active i s → span c.lo m s := by
  intro i hi s hs
  obtain ⟨hi,hlt⟩ := List.mem_filter.mp hi
  exact ⟨(h.complete _ (hz.subset hi) _ hs).1,
    lt_of_not_ge (fun hge => hn _ hi ⟨(of_decide_eq_true hlt).le,hge.trans_lt hs.2⟩)⟩

theorem right_complete (h : Ready X τ (r+1) A c) (hz : zs.Sublist c.todo) :
    ∀ i ∈ zs.filter (fun i => !firstSide X m i), ∀ s, X.Active i s → span m c.hi s := by
  intro i hi s hs
  obtain ⟨hi,hlt⟩ := List.mem_filter.mp hi
  have he : m ≤ X.start i := by simpa [firstSide] using hlt
  exact ⟨he.trans hs.1,(h.complete _ (hz.subset hi) _ hs).2⟩

theorem step_size (tag : ι ↪ ℕ) (h : Ready X τ (r+1) A c)
    (hc : Cut X A c.lo c.hi τ m) (hr : rs.Sublist ys) (hy : ys.Sublist c.todo)
    (he : ys.length + zs.length = c.todo.length) (hd : Disjoint A rs.toFinset)
    (hp : Applied X c.domain A rs.toFinset τ c.count c.row {m} t.count t.row) :
    let q := dispatch X tag c m rs gs t zs
    q.left.size + q.right.size ≤ c.size := by
  have hn := hr.nodup (hy.nodup h.records)
  have hl := h.tracks.send hd hn (left_child hc.2.1).subset hc.1 hp.old
  have hu := h.tracks.send hd hn (right_child hc.1).subset hc.2.1 hp.old
  have len {v : History ι} {T : Finset ι} {U : ℚ → Prop} {g : ι → ℕ}
      (hv : Represents X U T g v) : v.moving.length = (changing X T U).card :=
    (List.toFinset_card_of_nodup hv.nodup).symm.trans (congrArg Finset.card hv.exact_set)
  simp only [dispatch,Call.size,len hl,len hu,len h.tracks,Call.domain]
  have hw := moving_total (S := rs.toFinset) hc h.valid.external
  rw [List.toFinset_card_of_nodup hn] at hw
  have := hr.length_le
  have : (zs.filter (firstSide X m)).length + (zs.filter (fun i => !firstSide X m i)).length
      = zs.length := by simpa using (List.filter_append_perm (firstSide X m) zs).length_eq
  omega

end DSA.RAM.Grouping
