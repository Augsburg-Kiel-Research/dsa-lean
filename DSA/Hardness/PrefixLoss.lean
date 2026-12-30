/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.RoundData
public import DSA.Hardness.InitialMark
public import DSA.Hardness.PrefixBuild
public import DSA.Hardness.Advance
public import DSA.Hardness.FinalScan

@[expose] public section

/-!
# The prefix loss from arbitrary integral placements

The induction follows the construction backwards. Restrict a placement
to the previous prefix and obtain its lists. Both color scans then come
from the actual live requests. No bound on a number of failures is needed
as an input.
-/

namespace DSA.Hardness.Prefix
open Finset Spacing Trimming

variable {h a D K N w : ℕ}

private theorem first_list (ha : 0 < a) {y : Head.Timed.Id h → ℕ}
    (hp : (head h ha).Packed y (Head.Timed.peak h a+D)) (hd : D < a) :
    ∃ d : ((head h ha).line (by omega : 0 < 7*a) (head_uniform h ha) hp).Mark (2*h+1),
      d.kept = range (2*h+1) := by
  let P := head h ha
  let s := P.line (by omega : 0 < 7*a) (head_uniform h ha) hp
  let A := Head.Timed.atTime h (5*h)
  let f := Head.Timed.label y A
  have he : A.image y = s.all := by
    have hl := P.line_image (by omega : 0 < 7*a) (head_uniform h ha) hp
    change ((Head.Timed.input h ha).live (5*h : ℕ)).image y = s.all at hl
    rwa [Head.Timed.live_eq] at hl
  have hfit : (Head.Timed.input h ha).Fits (fun j => (y j : ℝ))
      ((Head.Timed.peak h a+D : ℕ) : ℝ) := hp
  have hi : Set.InjOn y ↑A := (Head.Timed.placed hfit).inj ha _
  have hor := Head.Timed.alternating_order hfit hd
  refine s.initial_mark (fun x => Head.finish (f x)) ?_ ?_
  · intro x hx
    obtain ⟨j,rfl⟩ := P.mem_sides.mp hx
    have hm : j.val ∈ A := Head.Timed.mem_atTime.mpr (P.parent_alive j)
    have hlabel : f (y j.val) = Head.Timed.tag j.val := Head.Timed.label_at hi hm
    have side (r : Bool) : y j.val ∈ P.side y r ↔ P.red j.val = r := by
      rw [mem_side]
      constructor
      · rintro ⟨k,hk,hkj⟩
        have h : k = j := P.last_injective hp hkj
        exact h ▸ hk
      · exact fun h => ⟨j,h,rfl⟩
    change (Head.finish (f (y j.val)) = .red ↔ y j.val ∈ P.side y true) ∧
      (Head.finish (f (y j.val)) = .blue ↔ y j.val ∈ P.side y false)
    rw [side,side,hlabel]
    have hn : Head.Timed.tag j.val ≠ .waiting := by
      have hh := Head.Timed.end_size j.val hm
      generalize j.val = v at hh ⊢
      rcases v with u | i | ⟨i,k⟩
      · simp [Head.Timed.tag]
      · simp [Head.Timed.units] at hh
      · cases k <;> simp [Head.Timed.tag]
    change (Head.finish (Head.Timed.tag j.val) = .red ↔
      decide (Head.Timed.tag j.val ≠ .blue) = true) ∧
      (Head.finish (Head.Timed.tag j.val) = .blue ↔
        decide (Head.Timed.tag j.val ≠ .blue) = false)
    generalize Head.Timed.tag j.val = v at hn ⊢
    cases v <;> first | decide | contradiction
  · rw [← he]
    change (Head.word (A.image y) f).map Head.finish = _ at hor
    simpa only [Head.word,List.map_map,Function.comp_def] using hor

def potential {H : ℕ} {s : Line H w} (d : s.Mark N) :=
  N - d.kept.card + 3*ends d.kept {0} {N-1}

private theorem next_list {s : Line (K+D) (21*a)} {t : Line (K+D) (7*a)}
    (R : TwoPhases K D a s t) (hn : N%2 = 1) (d : s.Mark N) :
    ∃ d' : t.Mark (3*N), potential d' * a ≤ 3 * potential d * a + 120 * D := by
  obtain ⟨d',r,b,hu,he⟩ := R.advance d hn
  exact ⟨d',exposed_step hu he (r.failure_bound a) (b.failure_bound a)⟩

private theorem odd (h d : ℕ) : length h d % 2 = 1 := by
  induction d with
  | zero => simp [length]
  | succ d ih =>
    have : length h (d+1) = 3*length h d := by unfold length; rw [pow_succ]; ring
    omega

/-- The factor three for expanding a list cancels the scale change in
each round. The resulting bound is linear in the number of rounds. -/
theorem prefix_lists (h d : ℕ) (ha : 0 < a) (hd : D < a*3^d)
    (hK : K = capacity h d a) (hn : N = length h d) (hw : w = 7*a)
    (y : (build h d a ha).J → ℕ)
    (hp : (build h d a ha).P.Packed y (K+D))
    (hu : (build h d a ha).P.Uniform w) (hpos : 0 < w) :
    ∃ c : ((build h d a ha).P.line hpos hu hp).Mark N,
      potential c * a ≤ d * (120*D) := by
  induction d generalizing a w N with
  | zero =>
    have hk : K = Head.Timed.peak h a := by simpa [capacity,length,Head.Timed.peak] using hK
    have hl : N = 2*h+1 := by simpa [length] using hn
    clear hK hn
    subst w K N
    obtain ⟨c,hc⟩ := first_list (h := h) ha hp (by simpa using hd)
    exact ⟨c,by simp [potential,hc,Line.initial_ends]⟩
  | succ d ih =>
    let p : Built := build h d (3*a) (by omega)
    have hcap : K = capacity h d (3*a) := by
      rw [hK]
      unfold capacity length
      rw [pow_succ]
      ring
    have he : N = 3*length h d := by rw [hn]; unfold length; rw [pow_succ]; ring
    clear hn
    subst N w
    have hs : Spec h d (3*a) p := specification _ _ _
    have hb : p.P.Uniform (21*a) := by rw [show 21*a = 7*(3*a) by omega]; exact hs.uniform
    have hy : (p.P.extend ha).Packed y (K+D) := hp
    have full (t : ℕ) (ht : t ≤ p.P.T+8) : (p.P.extend ha).input.load t = K := by
      rw [p.P.extend_load ha hb t ht,hs.full _ (min_le_right _ _),hcap]
    have prior : D < 3*a*3^d := by
      rw [show 3*a*3^d = a*3^(d+1) by rw [pow_succ]; ring]
      exact hd
    obtain ⟨c,hc⟩ := ih (a := 3*a) (by omega) prior hcap rfl
      (show 21*a = 7*(3*a) by omega) _ hy.restrict hb (by omega)
    obtain ⟨c',hc'⟩ := next_list (p.P.roundData hb hy full) (odd h d) c
    refine ⟨c', hc'.trans ?_⟩
    rw [Nat.succ_mul d, Nat.mul_assoc 3, Nat.mul_left_comm 3]
    exact Nat.add_le_add_right hc _

/-- Left endpoints of pairwise disjoint gaps of exactly the prescribed
width. Each end is a strip boundary or a surviving blue request. -/
structure Gaps (H w : ℕ) (blue A : Finset ℕ) : Prop where
  top : ∀ i ∈ A, i+w ≤ H
  left : ∀ i ∈ A, i = 0 ∨ ∃ z ∈ blue, z+w = i
  right : ∀ i ∈ A, i+w = H ∨ i+w ∈ blue
  clear : ∀ i ∈ A, ∀ z ∈ blue, z+w ≤ i ∨ i+w ≤ z
  apart : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → i+w ≤ j ∨ j+w ≤ i

variable {m : ℕ}

theorem extract_gaps {s : Line (K+D) w} (d : s.Mark (2*m-1))
    (htotal : s.all.card = 2*m-1) (hK : K = (2*m-1)*w) :
    ∃ A : Finset ℕ, Gaps (K+D) w s.blue A ∧ m ≤ A.card + potential d + D := by
  let good := (redTests d.kept (2*m-1)).filter (fun p => d.redHi p - d.redLo p = w)
  have he (i) (hi : i ∈ good) : d.redLo i + w = d.redHi i := by
    obtain ⟨hit,hgap⟩ := mem_filter.mp hi
    have := d.red_bounds _ hit
    omega
  have goodT (i) (hi : i ∈ good) : i ∈ redTests d.kept (2*m-1) := (mem_filter.mp hi).1
  have dis (i) (hi : i ∈ good) (j) (hj : j ∈ good) (hn : i ≠ j) :
      d.redLo i+w ≤ d.redLo j ∨ d.redLo j+w ≤ d.redLo i := by
    rw [he i hi, he j hj]
    exact d.red_disjoint _ _ (goodT _ hi) (goodT _ hj) hn
  have inj : Set.InjOn d.redLo ↑good := by
    intro i hi j hj eq
    by_contra hn
    have := dis i hi j hj hn
    have := s.pos
    omega
  refine ⟨good.image d.redLo,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    rw [he _ hi]
    exact d.red_top _ (goodT _ hi)
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact d.red_left _ (goodT _ hi)
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    rw [he _ hi]
    exact d.red_right _ (goodT _ hi)
  · intro p hp z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    rw [he _ hi]
    exact d.red_clear _ (goodT _ hi) z hz
  · intro p hp q hq hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    exact dis _ hi _ hj (fun e => hn (congrArg d.redLo e))
  · rw [card_image_of_injOn inj]
    refine (d.exact_count htotal hK).trans ?_
    unfold good potential
    omega

/-- The gap bound for any number of rounds and any scale, including
the scale two used for joining. The surplus only has to be small
relative to the unit of the initial merges. -/
theorem room_count (h d : ℕ) (ha : 0 < a) (hd : D < a*3^d)
    (hK : K = capacity h d a) (hm : 2*m-1 = length h d)
    (y : (build h d a ha).J → ℕ)
    (hp : (build h d a ha).P.Packed y (K+D)) :
    ∃ A : Finset ℕ, Gaps (K+D) (7*a) ((build h d a ha).P.side y false) A ∧
      (m - A.card)*a ≤ D*a + d*(120*D) := by
  have spec := specification h d ha
  have hw : 0 < 7*a := by omega
  obtain ⟨c,hc⟩ := prefix_lists h d ha hd hK hm rfl y hp spec.uniform hw
  have total := ((build h d a ha).P.line_card hw spec.uniform hp).trans
    (spec.terminals.trans hm.symm)
  obtain ⟨A,hA,hsize⟩ := extract_gaps c total (by rw [hm];exact hK)
  refine ⟨A,hA,?_⟩
  have h := Nat.mul_le_mul_right a (show m - A.card ≤ D + potential c by omega)
  rw [Nat.add_mul] at h
  exact h.trans (Nat.add_le_add_left hc _)

/-- In the basic construction the number of lost rooms is at most
twice the height excess. No scan or placement-order hypotheses remain. -/
theorem basic_rooms {L : ℕ} (h d : ℕ) (hL : 0 < L) (hd : d ≤ L)
    (small : D < 120*L*3^d)
    (hK : K = capacity h d (120*L)) (hm : 2*m-1 = length h d) :
    let b := build h d (120*L) (by omega)
    ∀ y : b.J → ℕ, b.P.Packed y (K+D) →
      ∃ A : Finset ℕ, Gaps (K+D) (840*L) (b.P.side y false) A ∧ m ≤ A.card + 2*D := by
  intro b y hp
  obtain ⟨A,hA,hc⟩ := room_count h d (show 0 < 120*L by omega) small hK hm y hp
  rw [show 7*(120*L) = 840*L by omega] at hA
  refine ⟨A,hA,?_⟩
  have he : m - A.card ≤ 2*D := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 120*L by omega)
    exact hc.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right (120*D) hd) _).trans_eq (by ring))
  omega

end DSA.Hardness.Prefix
