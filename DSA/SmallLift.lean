/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallUnit
public import DSA.BoxSharp

@[expose] public section

/-!
# Lifting the sharpened bound to boxes of packed groups

A group is a list of labels, so nonempty groups in a partition of
distinct labels are themselves distinct. This supplies the hypothesis
needed by the two-ledger algorithm on the hull instance.
-/
namespace DSA.Box.Fine
open Algorithm (Good Trays splice first first_spec splice_spec)

variable {ι : Type} {X : Instance ι} {b s : ℕ} {u : ℚ} {xs : List ι} {v : Trays ι}

theorem groups_nodup {gs : List (List ι)}
    (hn : gs.flatten.Nodup) (he : ∀ l ∈ gs, l ≠ []) : gs.Nodup := by
  induction gs with
  | nil => simp
  | cons l gs ih =>
    rw [List.flatten_cons,List.nodup_append] at hn
    refine List.nodup_cons.mpr ⟨?_,ih hn.2.1 (fun r hr => he r (List.mem_cons_of_mem _ hr))⟩
    intro hl
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (he l (List.mem_cons_self ..))
    exact hn.2.2 i hi i (List.mem_flatten.mpr ⟨l,hl,hi⟩) rfl

variable [DecidableEq ι]

def lift (X : Instance ι) (u : ℚ) (b s : ℕ) (v : Trays ι) : Trays ι :=
  let boxes := unit (onHulls X) b s v.groups
  ⟨boxes.map List.flatten, fun l =>
    splice X u (first (fun ls => decide (ls.flatten = l)) boxes []) v.offset⟩

theorem lift_spec (hd : xs.Nodup) (hg : Good X u xs v) (hu : 0 < u) (hb : 0 < b) (hs : 0 < s) :
    Good X (b*u) xs (lift X u b s v) ∧ ∀ t,
      charge X (b*u) (lift X u b s v).groups t ≤
      (1 + 2 / (s : ℚ)) * charge X u v.groups t + loss b s * u := by
  let boxes := unit (onHulls X) b s v.groups
  let gs := v.groups
  have h : UnitBoxes (onHulls X) b s gs boxes := unit_spec _ hb hs
    (groups_nodup (hg.perm.nodup_iff.mpr hd) hg.nonempty)
  have hn (l : List ι) (hl : l ∈ boxes.flatten) := hg.cover.packed l (h.perm.mem_iff.mp hl)
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · change (boxes.map List.flatten).flatten.Perm xs
    rw [← List.flatten_flatten]
    exact h.perm.flatten.trans hg.perm
  · intro ys hy
    obtain ⟨ls,hls,rfl⟩ := List.mem_map.mp hy
    exact ((h.room ls hls).splice hu (fun l hl => hn l (List.mem_flatten.mpr ⟨ls,hls,hl⟩))).1
  · intro ys hy
    obtain ⟨ls,hls,he⟩ := List.mem_map.mp hy
    let sel := first (fun ls => decide (ls.flatten = ys)) boxes []
    have hs' := first_spec (xs := boxes) (p := fun ls => decide (ls.flatten = ys))
      [] ⟨ls,hls,decide_eq_true he⟩
    have hsub (l : List ι) (hl : l ∈ sel) : l ∈ v.groups :=
      h.perm.mem_iff.mp (List.mem_flatten.mpr ⟨sel,hs'.1,hl⟩)
    change Inside X (b*u) ys (splice X u sel v.offset)
    have hsel : sel.flatten = ys := of_decide_eq_true hs'.2
    exact hsel ▸ splice_spec hu (fun l hl => hg.nonempty l (hsub l hl))
      (fun l hl => hg.inside l (hsub l hl)) (h.room sel hs'.1)
  · intro t
    change charge X (b*u) (boxes.map List.flatten) t ≤ (1 + 2 / (s : ℚ)) * charge X u gs t + loss b s * u
    have hu1 : units (active (onHulls X) t) gs = units (hull X t) gs := by
      apply congrArg List.length
      apply List.filter_congr
      intro l hl
      exact Bool.eq_iff_iff.mpr (by simp [active,onHulls_active X (hg.cover.packed l hl).1])
    have hu2 : units (hull X t) (boxes.map List.flatten) = units (hull (onHulls X) t) boxes := by
      rw [units,List.filter_map,List.length_map,units]
      apply congrArg List.length
      apply List.filter_congr
      intro ls hls
      exact hull_flatten X (fun l hl => (hn l (List.mem_flatten.mpr ⟨ls,hls,hl⟩)).1) t
    have hl := h.load t
    rw [committed,hu1,← hu2] at hl
    have hc : (s : ℚ) * (b * (units (hull X t) (boxes.map List.flatten) : ℚ)) ≤
        (s+2 : ℚ) * units (hull X t) gs + s * (loss b s : ℚ) := by exact_mod_cast hl
    have hpos : (0 : ℚ) < s := by exact_mod_cast hs
    rw [charge,charge]
    apply (mul_le_mul_iff_right₀ hpos).mp
    convert mul_le_mul_of_nonneg_right hc hu.le using 1 <;> field_simp

end DSA.Box.Fine
