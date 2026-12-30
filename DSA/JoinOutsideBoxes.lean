/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinOneSlot
public import DSA.SmallOrder
public import DSA.BoxLayout

@[expose] public section

/-!
# Keeping the central requests unchanged during pointwise boxing

Apply the existing pointwise box construction only to the complement
of the central set. The combined instance can be expanded into the
original instance, and the central load is charged just once.
-/

namespace DSA.Join.Pivot
open Finset Box Box.Algorithm
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] (X : Instance ι)
variable (t : ℚ) (v : Trays ι) {B : ℚ} (hb : 0 < B)

def rest := univ \ X.live t

abbrev TraysId := ↥(v.groups.toFinset)

def boxed : Instance (TraysId v) where
  start i := (onHulls X).start i.val
  stop i := (onHulls X).stop i.val
  height _ := B
  valid _ := (onHulls X).valid _
  pos _ := hb

def joint := Box.combine (Ordinary.restrictTo X (X.live t)) (boxed X v hb)

theorem side_height {r : Bool} (i) (hi : i ∈ side (joint X t v hb) t r) :
    (joint X t v hb).height i = B := by
  rcases i with i|i
  · exact False.elim (outside hi ((joint X t v hb).mem_live.mpr (X.mem_live.mp i.property)))
  · rfl

theorem rest_load (x : ℚ) :
    (Ordinary.restrictTo X (X.live t)).load x + amount X (rest X t).toList x = X.load x := by
  rw [amount_finset,Box.load_eq]
  have he : (∑ i ∈ X.live x, if i ∈ X.live t then X.height i else 0) =
      Availability.load (Ordinary.restrictTo X (X.live t))
        (Ordinary.restrictTo X (X.live t)).height x := by
    change _ = Availability.load _ (fun i : ↥(X.live t) => X.height i.val) _
    rw [Ordinary.restrict_load,← sum_filter]
    congr 1
    ext i
    simp [here,and_comm]
  rw [← he,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : X.Active i t <;> simp [rest,hi]

theorem boxes_load (hg : Good X B (rest X t).toList v) (x : ℚ) :
    (boxed X v hb).load x ≤ charge X B v.groups x := by
  let f (i : TraysId v) := i.val
  have hm : ∀ i ∈ (boxed X v hb).live x, f i ∈ (v.groups.filter (hull X x)).toFinset := by
    intro i hi
    have hh := List.mem_toFinset.mp i.property
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hh,
      (onHulls_active X (hg.nonempty _ hh) _).mp ((boxed X v hb).mem_live.mp hi)⟩)
  have hc := (card_le_card_of_injOn f hm (fun _ _ _ _ he => Subtype.ext he)).trans
    (List.toFinset_card_le _)
  rw [Instance.load]
  change (∑ _ ∈ (boxed X v hb).live x, B) ≤ _
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) hb.le

theorem joint_load {a E : ℚ} (ha : 1 ≤ a)
    (hg : Fine.Bound X B (rest X t).toList v a E) (x : ℚ) :
    (joint X t v hb).load x ≤ a*X.peak+E := by
  rw [joint,combine_total]
  have hh := (boxes_load X t v hb hg.good x).trans (hg.load x)
  have hu := mul_le_mul_of_nonneg_left ((rest_load X t x).le.trans (X.load_le_peak x))
    (show 0 ≤ a by linarith)
  have hv := le_mul_of_one_le_left ((Ordinary.restrictTo X (X.live t)).load_nonneg x) ha
  linarith

theorem joint_expansion (hg : Good X B (rest X t).toList v)
    {f : ι → ↥(X.live t) ⊕ TraysId v} {o : ι → ℚ}
    (ho : ∀ i, (∃ h : i ∈ X.live t, f i = .inl ⟨i,h⟩ ∧ o i = 0) ∨
      (∃ l : TraysId v, f i = .inr l ∧ i ∈ l.val ∧ o i = v.offset l.val i)) :
    Sweep.Expansion X (joint X t v hb) 1 f o := by
  refine ⟨zero_le_one,fun i x hx => ?_,fun i => ?_,fun i j hn hm hf => ?_⟩
  · rcases ho i with ⟨_,he,_⟩|⟨l,he,hi,_⟩
    · rw [he]; exact hx
    · rw [he]
      exact (onHulls_active X (hg.nonempty _ (List.mem_toFinset.mp l.property)) _).mpr
        (hull_contains X hi hx)
  · rcases ho i with ⟨_,he,hu⟩|⟨l,he,hi,hu⟩ <;> rw [he,hu,one_mul]
    · exact ⟨le_rfl,by rw [zero_add]; exact le_rfl⟩
    · have hs := hg.inside _ (List.mem_toFinset.mp l.property)
      exact ⟨hs.bottom i hi,hs.top i hi⟩
  · rcases ho i with ⟨_,he,_⟩|⟨l,he,hi,hu⟩ <;>
      rcases ho j with ⟨_,he',_⟩|⟨l',he',hj,hu'⟩ <;> rw [he,he'] at hf
    · exact False.elim (hn (congrArg Subtype.val (Sum.inl.inj hf)))
    · cases hf
    · cases hf
    · have hl := Sum.inr.inj hf
      subst l'
      rw [hu,hu']
      exact (hg.inside _ (List.mem_toFinset.mp l.property)).sep i hi j hj hn hm

theorem joint_restore (hg : Good X B (rest X t).toList v) {H : ℝ}
    (hh : (joint X t v hb).Feasible H) : X.Feasible H := by
  have he : ∀ i, ∃ (j : ↥(X.live t) ⊕ TraysId v) (o : ℚ),
      (∃ h : i ∈ X.live t, j = .inl ⟨i,h⟩ ∧ o = 0) ∨
      (∃ l : TraysId v, j = .inr l ∧ i ∈ l.val ∧ o = v.offset l.val i) := by
    intro i
    by_cases hi : i ∈ X.live t
    · exact ⟨_,_,Or.inl ⟨hi,rfl,rfl⟩⟩
    · have h : i ∈ v.groups.flatten := hg.perm.mem_iff.mpr
        (mem_toList.mpr (mem_sdiff.mpr ⟨mem_univ _,hi⟩))
      obtain ⟨l,hl,hi⟩ := List.mem_flatten.mp h
      exact ⟨_,_,Or.inr ⟨⟨l,List.mem_toFinset.mpr hl⟩,rfl,hi,rfl⟩⟩
  choose f o ho using he
  suffices Sweep.Expansion X (joint X t v hb) 1 f o by
    simpa using restore (by decide : (0:ℚ)<1) this hh
  exact joint_expansion X t v hb hg ho

end DSA.Join.Pivot
