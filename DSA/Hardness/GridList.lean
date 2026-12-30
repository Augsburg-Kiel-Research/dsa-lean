/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.GridAdvance

@[expose] public section

/-!
# Alternating lists in separate chambers

An isolated parent starts with both ends protected. Each chamber
retains its own two boundaries through all subsequent divisions.
-/

namespace DSA.Hardness.Grid.Band
open Finset Spacing Prefix

variable {ι : Type} [Fintype ι] {K T D H w : ℕ}

theorem singleton (s : Line H w) (width : H < 2*w) (red : ∃ x, x ∈ s.red) :
    ∃ c : s.Mark 1, potential c = 0 := by
  obtain ⟨x,hx⟩ := red
  have ha : x ∈ s.all := mem_union_left _ hx
  have uniq (y : ℕ) (hy : y ∈ s.all) : x = y := by
    by_contra hn
    have := s.top y hy
    have := s.top x ha
    rcases s.apart x ha y hy hn with h | h <;> omega
  have mark : ∃ c : s.Mark 1, c.kept = range 1 := by
    refine ⟨⟨range 1,fun _ => x,Subset.rfl,?_,fun _ _ _ => hx,?_,?_,
      fun _ y hy => (uniq y hy).le,fun _ y hy => (uniq y hy).ge⟩,rfl⟩
    · intro p hp q hq _
      have := mem_range.mp hp
      have := mem_range.mp hq
      omega
    · intro p hp he
      have := mem_range.mp hp
      omega
    · intro p _ hp
      have := mem_range.mp hp
      omega
  obtain ⟨c,hc⟩ := mark
  refine ⟨c,?_⟩
  rw [potential,hc,card_range]
  have h : Trimming.ends (range 1) {0} {0} = 0 := Line.initial_ends 0
  rw [show 1-1 = 0 by decide,h]

variable (B : Band ι (K+T)) (R : Type) [Fintype R]

theorem lists (d b : ℕ) (hb : 0 < b) (hK : K = Fintype.card R*(7*b*3^d))
    (total : K+T = B.walls.card + K + D) (hw : w = 7*b)
    (y : (Grid.build R d b hb).J → ℕ)
    (hp : (Grid.build R d b hb).P.Packed y (K+T))
    (h : B.Safe (Grid.build R d b hb).P y)
    (hu : (Grid.build R d b hb).P.Uniform w) (pos : 0 < w)
    (short : ∀ i, (B.c i).span < 2*(7*b*3^d))
    (root : ∀ i, ∃ r, y (parent R d hb r).val ∈ Ico (B.c i).lo (B.c i).hi) :
    ∃ c : ∀ i, ((B.c i).line ((Grid.build R d b hb).P.line pos hu hp)
      (h.last i pos hu hp)).Mark (3^d),
      (∑ i, potential (c i))*b ≤ d*(120*D) := by
  induction d generalizing b w with
  | zero =>
    subst w
    have pick (i : ι) :
        ∃ c : ((B.c i).line ((Grid.build R 0 b hb).P.line pos hu hp)
          (h.last i pos hu hp)).Mark 1, potential c = 0 := by
      apply singleton _ (by simpa using short i)
      obtain ⟨r,hr⟩ := root i
      let x := y (parent R 0 hb r).val
      refine ⟨x-(B.c i).lo,(B.c i).mem.mpr ?_⟩
      have h' : (B.c i).lo ≤ x ∧ x < (B.c i).hi := mem_Ico.mp hr
      rw [Nat.add_sub_of_le h'.1]
      refine ⟨by unfold Chamber.span; omega,?_⟩
      exact ((Grid.build R 0 b hb).P.mem_side).mpr
        ⟨⟨(parent R 0 hb r).val,rfl⟩,rfl,rfl⟩
    choose c hc using pick
    exact ⟨c,by simp [hc]⟩
  | succ d ih =>
    subst w
    let p := Grid.build R d (3*b) (by omega)
    have k : K = Fintype.card R*(7*(3*b)*3^d) := by rw [hK,pow_succ]; ring
    have hs : Grid.Spec R d (3*b) p := specification _ _ _
    have hb' : p.P.Uniform (21*b) := by rw [show 21*b = 7*(3*b) by omega]; exact hs.uniform
    have hy : (p.P.extend hb).Packed y (K+T) := hp
    have hh : B.Safe (p.P.extend hb) y := h
    have full (t : ℕ) (ht : t ≤ p.P.T+8) : (p.P.extend hb).input.load t = K := by
      rw [p.P.extend_load hb hb' t ht,hs.full _ (min_le_right _ _),k]
    have hn : 3^d%2 = 1 := by rw [Nat.pow_mod]; simp
    have sh (i : ι) : (B.c i).span < 2*(7*(3*b)*3^d) := by
      rw [show 7*(3*b)*3^d = 7*b*3^(d+1) by rw [pow_succ];ring]
      exact short i
    obtain ⟨c,hc⟩ := ih (b := 3*b) (by omega) k (w := 21*b) (by omega)
      _ hy.restrict hh.restrict hb' (by omega) sh root
    rw [pow_succ']
    obtain ⟨c',hc'⟩ := B.advance_all hn total hb' hy hh full c
    exact ⟨c',hc'.trans ((Nat.add_le_add_right hc (120*D)).trans_eq (Nat.succ_mul d (120*D)).symm)⟩

end DSA.Hardness.Grid.Band
