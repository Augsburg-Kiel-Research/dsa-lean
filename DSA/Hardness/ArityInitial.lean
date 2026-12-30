/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityState

@[expose] public section

namespace DSA.Hardness.Arity
open Finset

open Spacing.Division (Kind)
open Spacing.Division.Kind

namespace Phase

variable {ι : Type} {H r a D Φ : ℕ} {B : Grid.Band ι H} {blocked source : Finset ℕ}
    (P : Phase B r a D blocked source)
    {lo hi : ℕ → ℕ} {T R S : Finset ℕ} {c : Bool}

def Passes (lo hi : ℕ → ℕ) (T : Finset ℕ) :=
  ∀ i : Stage r, ∀ x ∈ (P.census lo hi T).good a i, P.Success lo hi i x

variable {P}

theorem tested_subset (P : Phase B r a D blocked source) (lo hi : ℕ → ℕ) (T : Finset ℕ)
    (i : Stage r) : (P.census lo hi T).good a i ⊆ T :=
  ((P.census lo hi T).good_subset a i).trans
    ((filter_subset _ _).trans (filter_subset _ _))

theorem Tight.quiet (h : P.Tight lo hi T) (sub : R ⊆ blocked) {x : ℕ} (hx : x ∈ T) :
    Quiet (lo x) (hi x) R := by
  intro t ht
  by_contra! e
  exact disjoint_left.mp (h.clear x hx) (mem_Ico.mpr e) (sub ht)

theorem Tight.one (h : P.Tight lo hi T) {G : Finset ℕ} (sub : G ⊆ T)
    {x : ℕ} (hx : x ∈ G) : Ico (lo x) (hi x) ∩ G = {x} := by
  have := h.inside x (sub hx)
  ext y
  rw [mem_inter,mem_Ico,mem_singleton]
  constructor
  · rintro ⟨⟨l,u⟩,hy⟩
    by_contra ne
    have := h.apart y (sub hy) x (sub hx) ne
    have := h.inside y (sub hy)
    omega
  · rintro rfl
    exact ⟨⟨this.1,this.2.1⟩,hx⟩

variable [Fintype ι]

theorem initial_points (c : Bool) (h : P.Tight lo hi T) (ok : P.Passes lo hi T)
    (u : R ⊆ blocked) (v : S ⊆ blocked) :
    points B c (R ∪ source) S + ((P.census lo hi T).good a 0).card ≤
    P.state c R S 0 + source.card := by
  let G := (P.census lo hi T).good a 0
  have sub : G ⊆ T := P.tested_subset lo hi T 0
  have good : G ⊆ source := fun x hx => (h.inside x (sub hx)).2.2
  have sw : ∀ i ∈ G, Swap B c 0 (lo i) (hi i) G R S (R ∪ P.moving 0) S := by
    intro i hi'
    have mi := sub hi'
    obtain ⟨_,_,p,_,_,_,_,_,_,eq,_⟩ := ok 0 i hi'
    have hp := mem_inter.mp (show p ∈ Ico (lo i) (hi i) ∩ P.row (current 0) by simp [eq])
    have ins := h.inside i mi
    refine ⟨_,_,_,_,_,le_rfl,le_rfl,h.chamber i mi,
      Gain.slide c (mem_Ico.mpr ⟨ins.1,ins.2.1⟩) hp.1,
      h.one sub hi',h.quiet u mi,h.quiet v mi,singleton_subset_iff.mpr ?_,empty_subset _⟩
    exact mem_union_right _ (show p ∈ P.moving (0 : Stage r).val by rw [P.moving_current]; exact hp.2)
  have start := simultaneous subset_union_left Subset.rfl
    (fun i hi j hj => h.apart i (sub hi) j (sub hj)) sw
  rw [Nat.mul_one] at start
  have loss := discard (B := B) (c := c) (S := S) (R := R ∪ G) (source \ G)
  rw [union_assoc,union_sdiff_of_subset good] at loss
  have n := card_sdiff_add_card_eq_card good
  rw [state,P.doneRows_empty,P.doneRows_empty,union_empty,union_empty]
  change points B c (R ∪ source) S + G.card ≤ _
  omega

private theorem fixed_member {j i : Stage r} (lt : j.val < i.val) {k : Kind}
    (hk : k = first ∨ k = last) : part j k ∈ Head.Timed.fixed i := by
  have hj : j ∈ Iio i := mem_Iio.mpr lt
  apply mem_union_left
  rcases hk with rfl|rfl
  · exact mem_union_left _ (mem_image_of_mem _ hj)
  · exact mem_union_right _ (mem_image_of_mem _ hj)

omit [Fintype ι] in
theorem swap_step (c : Bool) (h : P.Tight lo hi T) (ok : P.Passes lo hi T)
    (u : R ⊆ blocked) (v : S ⊆ blocked)
    (i : Stage r) (x : ℕ) (hx : x ∈ (P.census lo hi T).good a i) :
    Swap B c 1 (lo x) (hi x) (P.row (current i))
      (R ∪ P.doneRows first i.val) (S ∪ P.doneRows last i.val)
      (R ∪ P.doneRows first i.val ∪ P.row (part i first) ∪ P.row (part i second))
      (S ∪ P.doneRows last i.val ∪ P.row (part i last)) := by
  have tx := P.tested_subset lo hi T i hx
  obtain ⟨l,w,b,p,q,t,hl,hw,fixed,one,ep,eq,et,mb,mp,mq,mt,ord⟩ := ok i x hx
  have quiet {A : Finset ℕ} (a : A ⊆ blocked) {k : Kind} (hk : k = first ∨ k = last) :
      Quiet l w (A ∪ P.doneRows k i.val) := by
    intro z hz
    rcases mem_union.mp hz with m|m
    · have := h.quiet a tx z m
      omega
    · obtain ⟨j,hj,hz⟩ := P.doneRows_mem.mp m
      exact fixed _ (fixed_member hj hk) z hz
  obtain ⟨j,hj,hj'⟩ := h.chamber x tx
  have get {X : Finset ℕ} {y : ℕ} (e : Ico (lo x) (hi x) ∩ X = {y}) :
      y ∈ X := (mem_inter.mp (show y ∈ Ico (lo x) (hi x) ∩ X by simp [e])).2
  refine ⟨l,w,b,_,_,hl,hw,⟨j,by omega,by omega⟩,Gain.triple c mb mp mq mt ord,?_,
    quiet u (.inl rfl),quiet v (.inr rfl),
    insert_subset (mem_union_left _ (mem_union_right _ (get ep)))
      (singleton_subset_iff.mpr (mem_union_right _ (get et))),
    singleton_subset_iff.mpr (mem_union_right _ (get eq))⟩
  ext y
  rw [mem_inter,mem_singleton]
  constructor
  · rintro ⟨m,hy⟩
    have := mem_Ico.mp m
    have m' := mem_inter.mpr ⟨show y ∈ Ico (lo x) (hi x) from mem_Ico.mpr (by omega),hy⟩
    rwa [one,mem_singleton] at m'
  · rintro rfl
    exact ⟨mb,get one⟩

theorem next_points (c : Bool) (h : P.Tight lo hi T) (ok : P.Passes lo hi T)
    (u : R ⊆ blocked) (v : S ⊆ blocked) (i : Stage r) :
    P.state c R S i.val + ((P.census lo hi T).good a i).card * 2 ≤
      P.state c R S (i.val+1) + source.card := by
  have sub := P.tested_subset lo hi T i
  have s := simultaneous (subset_union_left.trans subset_union_left) subset_union_left
    (fun x hx y hy => h.apart x (sub hx) y (sub hy)) (swap_step c h ok u v i)
  rw [state,state,P.moving_current,P.moving_next,P.doneRows_next,P.doneRows_next,
    ← union_assoc R, ← union_assoc S]
  exact s.trans (Nat.add_le_add_left (P.row_card _) _)

end Phase

end DSA.Hardness.Arity
