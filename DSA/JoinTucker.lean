/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinSubdivision

@[expose] public section

/-!
# A finite antipodal labeling lemma

A compatible antipodal labeling on all nonempty signed subsets of n
coordinates uses at least n unsigned labels. Projecting the parity
identity along one coordinate at a time proves the obstruction.
-/

namespace DSA.Join.Tucker
open Finset

variable {n m : ℕ} {S : Face} {f : Face → Vertex} {q : Cochain Vertex}

def IdentityAt (q : Cochain Vertex) (n : ℕ) :=
  q ∅ = 1 ∧ ∀ S, Legal n S → q S + q (rev S) = delta q S

def project (n : ℕ) (q : Cochain Vertex) (S : Face) :=
  q (insert (n,true) S) + q (insert (n,false) S)

theorem fresh (hw : Within S n) (b : Bool) : (n,b) ∉ S :=
  fun h => lt_irrefl _ (hw _ h)

theorem extend (hv : Valid S) (hw : Within S n) (b : Bool) :
    Legal (n+1) (insert (n,b) S) := by
  refine ⟨?_,?_,insert_nonempty _ _⟩
  · intro v h
    rcases mem_insert.mp h with rfl|hs
    · simp [opp,fresh hw]
    · intro h'
      rcases mem_insert.mp h' with he|hu
      · exact lt_irrefl n ((congrArg Prod.fst he).symm.trans_lt (hw v hs))
      · exact hv _ hs hu
  · intro v h
    rcases mem_insert.mp h with rfl|hs
    · exact Nat.lt_succ_self _
    · exact (hw v hs).trans (Nat.lt_succ_self _)

theorem projected (h : IdentityAt q (n+1)) : IdentityAt (project n q) n := by
  constructor
  · have hh := h.2 _ (extend (S := ∅) (by simp [Valid]) (by simp [Within]) true)
    simpa [project,rev,opp,delta,h.1] using hh
  · intro S hs
    have hu := h.2 _ (extend hs.valid hs.within true)
    have hv := h.2 _ (extend hs.valid hs.within false)
    rw [rev_insert,delta_insert _ (fresh hs.within true)] at hu
    rw [rev_insert,delta_insert _ (fresh hs.within false)] at hv
    have he := congrArg₂ (· + ·) hu hv
    rw [add_add_add_comm (q S) _ (q S),twice,zero_add] at he
    unfold delta at he
    rw [← sum_add_distrib] at he
    apply Eq.trans _ he
    simp [project,opp]
    rw [add_add_add_comm (q (insert (n,true) S)) (q (insert (n,false) (rev S))),
      add_comm (q (insert (n,false) (rev S))) (q (insert (n,true) (rev S)))]

theorem full (h : IdentityAt q n) :
    ∃ S, Valid S ∧ Within S n ∧ S.card = n ∧ q S ≠ 0 := by
  induction n generalizing q with
  | zero => exact ⟨∅,by simp [Valid],by simp [Within],rfl,by rw [h.1]; decide⟩
  | succ n ih =>
    obtain ⟨S,hv,hw,hc,hn⟩ := ih (projected h)
    have hx : ∃ b, q (insert (n,b) S) ≠ 0 := by
      by_contra! ha
      exact hn (by rw [project,ha,ha,add_zero])
    obtain ⟨b,hb⟩ := hx
    have he := extend hv hw b
    exact ⟨_,he.valid,he.within,by rw [card_insert_of_notMem (fresh hw b),hc],hb⟩

theorem Labeling.dimension (h : Labeling n m f) : n ≤ m := by
  let q := fun S => subdiv (pull phi f) S ∅
  have he : IdentityAt q n := by
    refine ⟨?_,fun S hs => ?_⟩
    · simp [q,pull]
    · have hp := h.relation (Fit.empty hs) (Or.inl hs.live)
      simpa only [q,image_empty,delta,sum_empty,add_zero] using hp
  obtain ⟨S,hv,hw,hc,hn⟩ := full he
  by_contra! hlt
  have hs : Legal n S := ⟨hv,hw,card_pos.mp (by omega)⟩
  exact hn (h.large (Fit.empty hs) (by simp [hc,hlt]))

end DSA.Join.Tucker
