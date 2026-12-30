/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinBoundary

@[expose] public section

/-!
# Within-phase separation forces a large excess

At every event between two different arrivals or departures of a
matched pair the common box is partially occupied. Thus an
undercharged request cannot have a distinct partner.
-/

namespace DSA.Join.Phases.Schedule
open Finset
open scoped Classical

variable {α β : Type} [Fintype α] {m R b D : ℕ} {T : Schedule α m R}
variable {box : α → β} {i j : α} {p a c : ℕ}

theorem arrival_gap (h : T.Packing box b D) (hi : T.enter i = p) (hj : T.enter j = p)
    (he : box i = box j) (x : ℕ) (hl : T.x i ≤ x) (hu : x < T.x j) :
    T.Vacant box b (box i) (p*m+x+1) := by
  subst p
  have hh : T.enter i*m+x+1 ≤ (T.enter i+1)*m := by
    rw [add_mul,one_mul]; have := T.xb j; omega
  have hs := T.increasing (T.odd i) (by omega) hh
  have ha := T.mem_live.mp (T.arrival i)
  have hk : i ∈ T.live (T.enter i*m+x+1) :=
    T.mem_live.mpr ⟨by rw [start]; omega,hh.trans_lt ha.2⟩
  have hn : j ∉ T.live (T.enter i*m+x+1) := by
    rw [mem_live,start,hj]; omega
  exact h.vacant hs hk (by rw [← hj]; exact T.arrival j) hn rfl he.symm

theorem departure_gap (h : T.Packing box b D) (hi : T.leave i = p) (hj : T.leave j = p)
    (he : box i = box j) (x : ℕ) (hl : T.y i ≤ x) (hu : x < T.y j) :
    T.Vacant box b (box i) (p*m+x+1) := by
  subst p
  have hh : T.leave i*m+x+1 ≤ (T.leave i+1)*m := by
    rw [add_mul,one_mul]; have := T.yb j; omega
  have hs := T.decreasing (T.even i) (by omega) hh
  have ha := T.mem_live.mp (T.departure j)
  rw [hj] at ha
  have hk : j ∈ T.live (T.leave i*m+x+1) :=
    T.mem_live.mpr ⟨by omega,by rw [stop,hj]; omega⟩
  have hn : i ∉ T.live (T.leave i*m+x+1) := by rw [mem_live,stop]; omega
  exact h.vacant hs hk (T.departure i) hn he.symm rfl

theorem Cheap.gap (hc : T.Cheap box b i) (hp : p < R) (hi : i ∈ T.cohort p)
    (hu : c < m) (hg : ∀ x, a ≤ x → x < c → T.Vacant box b (box i) (p*m+x+1)) :
    c < a + T.w i := by
  have hh := hc p hp hi
  have hl : c-a ≤ ∑ x ∈ range m, T.fee box b (p*m+x+1) i := by
    calc
      _ = ∑ _ ∈ Ico a c, (1:ℕ) := by simp
      _ = ∑ x ∈ Ico a c, T.fee box b (p*m+x+1) i := by
        apply sum_congr rfl
        intro x hx
        obtain ⟨hs,ht⟩ := mem_Ico.mp hx
        exact (ite_eq_left (hg x hs ht)).symm
      _ ≤ _ := sum_le_sum_of_subset (fun x hx => mem_range.mpr ((mem_Ico.mp hx).2.trans hu))
  unfold charge at hh
  omega

theorem not_cheap (h : T.Packing box b D) (hb : 2 ≤ b) (i) : ¬T.Cheap box b i := by
  intro hc
  obtain ⟨j,hn,he,hj⟩ := hc.partner h hb
  have hk := hc.same_leave h hj he
  apply hn
  symm
  apply T.distinct i j hj.symm hk.symm
  · apply hc.gap (T.enter_bound i) (T.at_enter i) (T.xb i)
    intro x hx hu
    rw [← he]
    exact arrival_gap h hj rfl he x hx hu
  · exact hc.gap (T.enter_bound i) (T.at_enter i) (T.xb j) (arrival_gap h rfl hj he.symm)
  · apply hc.gap (T.bound i) (T.at_leave i) (T.yb i)
    intro x hx hu
    rw [← he]
    exact departure_gap h hk rfl he x hx hu
  · exact hc.gap (T.bound i) (T.at_leave i) (T.yb j) (departure_gap h rfl hk he.symm)

theorem weight_bound (h : T.Packing box b D) (hb : 2 ≤ b) :
    ∑ i, T.w i ≤ R*(6*m*(b*D)) := by
  have hh (i : α) : T.w i ≤ ∑ p ∈ range R, T.debt box b p i := by
    by_contra! hlt
    apply not_cheap h hb i
    intro p hp hi
    have hu := single_le_sum (f := fun q => T.debt box b q i)
      (fun q _ => Nat.zero_le _) (mem_range.mpr hp)
    rw [show T.debt box b p i = T.charge box b p i from ite_eq_left hi] at hu
    exact hu.trans_lt hlt
  apply le_trans (sum_le_sum (fun i _ => hh i))
  rw [sum_comm]
  simpa using sum_le_card_nsmul (range R) (fun p => ∑ i, T.debt box b p i)
    (6*m*(b*D)) (fun p _ => h.phase_cost p)

end DSA.Join.Phases.Schedule
