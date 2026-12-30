/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinPathLoss

@[expose] public section

/-!
# The fixed unit-height packing

Rows are indexed from zero. Each has 2h+1 positions: the root and
two positions at each positive depth. Different vertices sharing a
position have disjoint lifetimes.
-/

namespace DSA.Join.Binary
open Finset
open scoped Classical

variable {h m : ℕ}

theorem simultaneous (h : ℕ) (t : ℚ) :
    (univ.filter (fun v : Node h => (span v.val).active t)).card ≤ 2*h+1 := by
  let f (v : Node h) := track v.val
  have hm : ∀ i ∈ univ.filter (fun v : Node h => (span v.val).active t), f i ∈ range (2*h+1) := by
    intro i _
    have := track_bound i.val
    have := mem_trees.mp i.property
    unfold f
    rw [mem_range]
    omega
  have hi : Set.InjOn f (↑(univ.filter (fun v : Node h => (span v.val).active t)) : Set (Node h)) := by
    intro i hi j hj he
    apply Subtype.ext
    by_contra hn
    exact (tracks _ _ hn he).not_both (mem_filter.mp hi).2 (mem_filter.mp hj).2
  simpa using card_le_card_of_injOn f hm hi

def pieces (h m : ℕ) := m*(2*h+1)

theorem pieces_pos (h : ℕ) (hm : 1 ≤ m) : 0 < pieces h m :=
  Nat.mul_pos hm (Nat.succ_pos _)

noncomputable def instanceOf (h : ℕ) (hm : 1 ≤ m) : Instance (Job h m) where
  start i := (span i.1.val).l
  stop i := (span i.1.val).r
  height _ := 1/(pieces h m : ℚ)
  valid i := (span i.1.val).lt
  pos _ := one_div_pos.mpr (by exact_mod_cast pieces_pos h hm)

def index (i : Job h m) := i.2.val*(2*h+1) + track i.1.val

theorem index_bound (i : Job h m) : index i + 1 ≤ (i.2.val+1)*(2*h+1) := by
  have := track_bound i.1.val
  have := mem_trees.mp i.1.property
  rw [index,Nat.succ_mul i.2.val]
  omega

theorem top (i : Job h m) : index i + 1 ≤ pieces h m :=
  (index_bound i).trans (Nat.mul_le_mul_right _ i.2.isLt)

theorem index_equal {i j : Job h m} (he : index i = index j) :
    i.2 = j.2 ∧ track i.1.val = track j.1.val := by
  have lt (u v : Job h m) (hl : u.2 < v.2) : index u < index v :=
    (index_bound u).trans ((Nat.mul_le_mul_right _ (show u.2.val+1 ≤ v.2.val from hl)).trans
      (Nat.le_add_right _ _))
  have hr := le_antisymm (le_of_not_gt (fun hl => (lt j i hl).ne he.symm))
    (le_of_not_gt (fun hl => (lt i j hl).ne he))
  rw [index,index,hr] at he
  exact ⟨hr,Nat.add_left_cancel he⟩

noncomputable def bottom (i : Job h m) : ℝ := index i / (pieces h m : ℝ)

theorem row (hm : 1 ≤ m) (i : Job h m) :
    (i.2.val:ℝ)/m ≤ bottom i ∧
    bottom i + (instanceOf h hm).height i ≤ ((i.2.val:ℝ)+1)/m := by
  have hp : (0:ℝ) < pieces h m := by exact_mod_cast pieces_pos h hm
  have he (r : ℕ) : (r:ℝ)/m = ((r*(2*h+1):ℕ):ℝ)/(pieces h m) := by
    rw [pieces,Nat.cast_mul,Nat.cast_mul]
    exact (mul_div_mul_right _ _ (by positivity)).symm
  rw [he,← Nat.cast_add_one,he]
  refine ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) hp.le,?_⟩
  simp only [instanceOf,bottom,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast index_bound i) hp.le

theorem packing (h : ℕ) (hm : 1 ≤ m) : (instanceOf h hm).Fits bottom 1 := by
  have hp : (0:ℝ) < pieces h m := by exact_mod_cast pieces_pos h hm
  have step (i j : Job h m) (hl : index i < index j) :
      bottom i + (instanceOf h hm).height i ≤ bottom j := by
    simp only [instanceOf,bottom,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show index i+1 ≤ index j from hl)) hp.le
  refine ⟨zero_le_one,fun i => div_nonneg (Nat.cast_nonneg _) hp.le,
    fun i => ?_,fun i j hn hx => ?_⟩
  · simp only [instanceOf,bottom,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,← add_div]
    exact (div_le_one hp).mpr (by exact_mod_cast top i)
  · have he : index i ≠ index j := by
      intro he
      obtain ⟨hr,ht⟩ := index_equal he
      have hv : i.1.val ≠ j.1.val := fun he => hn (Prod.ext (Subtype.ext he) hr)
      rcases tracks _ _ hv ht with hl|hl
      · exact hl.not_gt hx.2
      · exact hl.not_gt hx.1
    exact (lt_or_gt_of_ne he).imp (step i j) (step j i)

theorem common_slot (v : Word) :
    ∃ t, ∀ w : Word, w <+: v → (span w).active t := by
  induction v using List.reverseRecOn with
  | nil =>
    refine ⟨(span []).l,fun w hw => ?_⟩
    rw [hw.eq_of_length_le (Nat.zero_le _)]
    exact ⟨le_rfl,(span []).lt⟩
  | append_singleton v b _ =>
    let t := max (span v).l (span (v++[b])).l
    have hc := (crossing v (v++[b])).mpr (Or.inr ⟨b,rfl⟩)
    have hl : (span v).active t ∧ (span (v++[b])).active t := by
      rcases hc with h|h
      · exact ⟨⟨le_max_left _ _,max_lt (span v).lt h.2.1⟩,
          ⟨le_max_right _ _,max_lt (h.1.trans (span _).lt) (span _).lt⟩⟩
      · exact ⟨⟨le_max_left _ _,max_lt (span v).lt (h.1.trans (span _).lt)⟩,
          ⟨le_max_right _ _,max_lt h.2.1 (span _).lt⟩⟩
    refine ⟨t,fun w hw => ?_⟩
    by_cases hw' : w = v++[b]
    · exact hw' ▸ hl.2
    have hp : w <+: v := by
      rcases List.prefix_or_prefix_of_prefix hw (List.prefix_append v [b]) with ha|ha
      · exact ha
      · have := hw.length_le
        have := ha.length_le
        have hn : w.length ≠ (v++[b]).length := fun h => hw' (hw.eq_of_length h)
        simp only [List.length_append,List.length_cons,List.length_nil] at *
        rw [ha.eq_of_length (by omega)]
    by_cases hh : w = v
    · exact hh ▸ hl.1
    obtain ⟨u,hu⟩ := hp
    have hu' : 0 < u.length := by
      by_contra! hn
      have := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
      exact hh (by simpa [this] using hu)
    have he := within w (u++[b]) (by simp; omega)
    rw [← List.append_assoc,hu] at he
    exact ⟨he.1.le.trans hl.2.1,hl.2.2.trans he.2⟩

end DSA.Join.Binary
