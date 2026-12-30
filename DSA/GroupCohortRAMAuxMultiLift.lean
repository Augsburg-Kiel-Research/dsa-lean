/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxMultiPool

@[expose] public section

namespace DSA.RAM.UnitHeap.Multi
open Box
variable {B W i j k : ℕ} {D : Data B W} {P : Pool W}
    {X Y : Instance ℕ} {l r f row : ℕ → ℕ} {ps : Fast.Located ℕ}

namespace Data

def feed (D : Data B W) (P : Pool W) (k j : ℕ) := extend P.deck.size (D.fresh k j)
def child (D : Data B W) (P : Pool W) (k j i : ℕ) :=
  if P.host i < D.n then P.host i else
    if i ∈ D.fresh k j then P.deck.size+i else P.deck.size+D.n

def lift (D : Data B W) (P : Pool W) (k j : ℕ) (Q : Deck W)
    (f row : ℕ → ℕ) : Pool W where
  deck := Q
  host i := if D.child P k j i < P.deck.size + D.n then f (D.child P k j i) else D.n
  num i := if D.child P k j i < P.deck.size + D.n then
    2^(D.J-j) * row (D.child P k j i) + P.num i else 0
  den i := if D.child P k j i < P.deck.size + D.n then D.stride k else 0

end Data

namespace Column

theorem feed_len (h : Column D k (j+1) P) : (D.feed P k j).length ≤ (D.current k j).length := by
  rw [Data.feed,extend_length,← (D.current_split k j).length_eq,List.length_append]
  exact Nat.add_le_add_right h.size _

theorem child_place (h : Column D k (j+1) P) :
    Place D.X (P.deck.add D.jobs).X (D.current k j) (D.feed P k j)
      (D.stepWidth k j) (D.child P k j) (P.addr D.L) := by
  refine Place.add (A:=P.deck) (C:=D.jobs) h.place
    (Place.singles (X:=D.X) (fun _ hi => (D.fresh_match hi).1)) (D.current_split k j) ?_ ?_
  · intro i hi
    have hu := (h.toSound.index hi).trans_le (h.size.trans (D.current_le k _))
    simp [Data.child,hu]
  · intro i hi
    have hx : i ∉ D.current k (j+1) := by
      have := D.mem_fresh.mp hi
      rw [D.mem_current]
      omega
    obtain ⟨he,hf,_⟩ := h.missing _ (D.mem_fresh.mp hi).1 hx
    simp [Data.child,he,hi,Pool.addr,hf]

theorem present (h : Column D k (j+1) P) (hi : i ∈ D.current k j) :
    D.child P k j i < P.deck.size + D.n :=
  extend_labels (k:=P.deck.size) (n:=D.n) (ys:=D.fresh k j)
    (fun _ ha => (D.mem_fresh.mp ha).1) _ (h.child_place.index _ hi)

theorem absent (h : Column D k (j+1) P) (hi : i < D.n) (hn : i ∉ D.current k j) :
    D.child P k j i = P.deck.size + D.n := by
  have he := mt (D.current_split k j).mem_iff.mp hn
  rw [List.mem_append,not_or] at he
  simp [Data.child,(h.missing _ hi he.1).1,he.2]

theorem previous (h : Column D k (j+1) P) (hi : i ∈ D.current k j) :
    P.addr D.L i = P.num i * D.L / D.stride k := by
  by_cases hh : i ∈ D.current k (j+1)
  · rw [Pool.addr,h.constant _ hh]
  · simp [Pool.addr,(h.missing _ (D.mem_current.mp hi).1 hh).2.1]

theorem offset (h : Column D k (j+1) P) (hk : 0 < k) (hj : j ≤ D.J)
    (Q : Deck W) (f row : ℕ → ℕ) (hi : i ∈ D.current k j) :
    (D.lift P k j Q f row).addr D.L i =
      above (D.stepWidth k j) (D.child P k j) row (P.addr D.L) i := by
  simp only [Pool.addr,Data.lift,ite_eq_left (h.present hi)]
  rw [above,h.previous hi,D.step_eq hk hj]
  push_cast
  ring

theorem bound_next (h : Column D k (j+1) P) (hk : 2*D.p ≤ k) (hu : k < 4*D.p)
    (hh : Hulls W (P.deck.add D.jobs).X (D.feed P k j) ps Y l r f row)
    (hb : UnitBoxes (P.deck.add D.jobs).X (Data.rows k j) (D.strips j)
      (D.feed P k j) (Fast.groups ps)) (t : ℚ) :
    amp D.p j * costAt Y (D.capAt k j) (List.range ps.length) t ≤
      D.mult * amount D.X (D.current k j) t + slack D.p D.H j := by
  have hk' : 0 < k := by have := D.ppos;omega
  have hw := D.size_pos hk' j
  have hl := hh.charge hb hw (accuracy_pos D.ppos j) t
  rw [D.next_eq hk' j,Data.feed,Deck.cost] at hl
  have hrow : 0 < Data.rows k j ∧ Data.rows k j ≤ 4*D.p := by
    have := D.ppos
    cases j <;> simp only [Data.rows] <;> omega
  have ha := singleton_cost (X:=D.X) (p:=D.p) (h:=D.H) (k:=k) (j:=j) (xs:=D.fresh k j)
    t (fun _ hi => D.fresh_match hi)
  have hc : 0 ≤ P.deck.bill (D.stepWidth k j) t := mul_nonneg hw.le (Nat.cast_nonneg _)
  have he := step_bound D.pbig D.Hpos hk hrow.1 hrow.2 j
    (add_le_add_right ha (P.deck.bill (D.stepWidth k j) t))
    (add_nonneg hc (mul_nonneg (by unfold inflation;positivity) (amount_nonneg _ _ _)))
    (le_refl 0) hl
  have hm := mul_le_mul_of_nonneg_right (amp_inflation D.pbig (j+1))
    (amount_nonneg D.X (D.fresh k j) t)
  have ho := h.bound t
  rw [Data.capAt] at ho
  rw [amount_split D.X (D.current_split k j)]
  unfold Data.mult at *
  linarith [slack_nonneg D.Hpos.le D.p (j+1)]

theorem next (h : Column D k (j+1) P) (hk : 2*D.p ≤ k) (hu : k < 4*D.p) (hj : j ≤ D.J)
    (hh : Hulls W (P.deck.add D.jobs).X (D.feed P k j) ps Y l r f row)
    (hb : UnitBoxes (P.deck.add D.jobs).X (Data.rows k j) (D.strips j)
      (D.feed P k j) (Fast.groups ps))
    (hc : Fast.LocatedCorrect (P.deck.add D.jobs).X (Data.rows k j) ps) :
    Column D k j (D.lift P k j ⟨ps.length,Y,l,r,hh.ranked,hh.cap⟩ f row) := by
  have hk' : 0 < k := by have := D.ppos;omega
  refine ⟨⟨?_,(groupCount hb).trans h.feed_len,?_,?_,D.cap_lim hk' _⟩,?_,h.bound_next hk hu hh hb⟩
  · have hg := h.child_place.raise (D.size_pos hk' j) hh hc
    rw [D.next_eq hk' j] at hg
    exact hg.move (fun _ => Iff.rfl) (fun i hi => by simp [Data.lift,h.present hi])
      (fun i hi => h.offset hk' hj _ _ _ hi)
  · intro i hi hn
    simp [Data.lift,h.absent hi hn]
  · intro i hi
    simp only [Data.lift,ite_eq_left (h.present hi)]
    exact ⟨Nat.mul_pos hk' (by positivity),Nat.mul_le_mul_right _ hu.le⟩
  · intro i hi
    simp [Data.lift,h.present hi]

end Column
end DSA.RAM.UnitHeap.Multi
