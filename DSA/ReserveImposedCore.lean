/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveImposedStep

/-!
# Whole fine cells in an envelope in the imposed band

The core has at least half the request height. At any earlier depth its
complete cells are free of earlier active envelopes. Use the gap at the
comparison slot, common to all row periods of the same copy.
-/

@[expose] public section

namespace DSA.Parameters.Trial

open Finset Reserve Time

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H) (y : ι → ℚ) (i : Fin D) (q : Ranked ι)

def wholePart := ((T.mesh y).row (fun _ => False)).core (i.val+2) (T.strip y q.label)

theorem whole_subset : T.wholePart y i q ⊆ T.strip y q.label :=
  sdiff_subset

theorem level_width (j : ℕ) (hj : j ≤ D+1) (d : ℕ) (P : Finset ℚ) (x : T.Atom y) :
    Demand.width (T.mesh y).mass
      (univ.filter fun r => (T.region y d P).cell j x = (T.region y d P).cell j r) =
        Scales.w (base D) j := by
  have he : (univ.filter fun r => (T.region y d P).cell j x = (T.region y d P).cell j r) =
      (T.mesh y).fiber j ((T.mesh y).index j x) := by
    ext r
    simp only [mem_filter,mem_univ,true_and,Mesh.mem_fiber]
    exact eq_comm
  rw [he,(T.mesh y).width_at hj]

variable {T y i q} {t : ℚ} {z : Coins ι D} {d : ℕ} {x w : T.Atom y}

theorem enlargement_small (hd : 1024 ≤ D) : enlargement D ≤ 2 := by
  have hb : (4 : ℚ) ≤ D := by exact_mod_cast (show 4 ≤ D by omega)
  have he : error D ≤ 1/4 :=
    (error_le hd).trans (one_div_le_one_div_of_le (by norm_num) hb)
  unfold enlargement
  linarith

theorem ImposedAt.card (hb : T.ImposedAt y z t q i) (h : T.Witness y) :
    (T.strip y q.label).card ≤ (T.mesh y).radius i := by
  have hs : (8 : ℚ) ≤ base D := by
    have := T.large
    have := base_large T.large
    exact_mod_cast (show 8 ≤ base D by omega)
  have hh : (2 : ℚ) ≤ (base D : ℚ)^6 :=
    le_trans (by linarith : 2 ≤ (base D : ℚ)) (le_self_pow₀ (by linarith) (by decide))
  apply (T.mesh y).gap_card
  rw [h.width]
  change enlargement D * T.rounded.height q.label ≤ _
  exact mul_le_mul ((enlargement_small T.large).trans hh) hb.2.1.le
    (T.rounded.pos _).le (by positivity)

theorem ImposedAt.close (hb : T.ImposedAt y z t q i) (h : T.Witness y)
    (hx : x ∈ T.strip y q.label) (hw : w ∈ T.strip y q.label) :
    x.val < w.val + (T.mesh y).radius i :=
  ((T.mesh y).interval_count (T.strip_interval y _) hw hx).trans_le
    (Nat.add_le_add_left (hb.card h) _)

theorem ImposedAt.whole_width (hb : T.ImposedAt y z t q i) (h : T.Witness y) :
    Scales.lower (base D) i.val ≤ Demand.width (T.mesh y).mass (T.wholePart y i q) ∧
      T.rounded.height q.label ≤ 2 * Demand.width (T.mesh y).mass (T.wholePart y i q) := by
  have hs : 8 ≤ base D := by have := T.large; have := base_large T.large; omega
  have h₁ : (1 / (base D : ℚ))^4 ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one (by exact Nat.cast_pos.mpr (Address.base_pos T.large))).mpr
      (by exact_mod_cast (show 1 ≤ base D by omega)))
  have hh := (Scales.overhang hs i.val).trans (mul_le_of_le_one_left
    (Scales.lower_pos (Address.base_pos T.large) _).le h₁)
  have hk : Demand.width (T.mesh y).mass (T.strip y q.label) -
      2 * Scales.w (base D) (i.val+2) ≤ Demand.width (T.mesh y).mass (T.wholePart y i q) :=
    (T.region y 0 ∅).core_width _ (fun x => ((T.mesh y).mass_pos x).le)
      (fun x => (T.level_width y _ (by omega) _ _ x).le) (h.nonempty_strip _)
      (T.strip_interval y _)
  have hp := h.size_le q.label
  have h₀ := hb.1
  unfold Scales.lower at hh ⊢
  constructor <;> linarith [T.rounded.pos q.label]

theorem ImposedAt.free_gap (hb : T.ImposedAt y z t q i) (h : T.Witness y)
    (hq : q ∈ T.rankedAt T.root t) (hd : d ≤ q.depth) :
    ∃ g, (T.region y d {t}).Gap (i.val+2) g ∧ T.wholePart y i q ⊆ g ∧
      Scales.lower (base D) i.val ≤ Demand.width (T.mesh y).mass g := by
  let R := T.region y d {t}
  have hw := (hb.whole_width h).1
  have hn : (T.wholePart y i q).Nonempty := by
    by_contra ht
    rw [not_nonempty_iff_eq_empty.mp ht,Demand.width,sum_empty] at hw
    exact (Scales.lower_pos (Address.base_pos T.large) _).not_ge hw
  have hf : R.free (i.val+2) (T.wholePart y i q) := by
    intro x hx ho
    obtain ⟨w,⟨t',ht,hp⟩,he⟩ := ho
    obtain rfl := mem_singleton.mp ht
    have hw := ((R.mem_core _).mp hx).2 w he
    exact h.avoids_previous hq hd hw hp
  have hc : interval (T.wholePart y i q) := R.core_interval _ (T.strip_interval y _)
  obtain ⟨g,hg,hsub⟩ := R.find_gap _ hn hc hf
  exact ⟨g,hg,hsub,hw.trans (Demand.width_mono (fun x => ((T.mesh y).mass_pos x).le) hsub)⟩

end DSA.Parameters.Trial
