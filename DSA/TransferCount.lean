/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.HomeCost

@[expose] public section

/-!
# Number of simultaneous transfer groups

At each step at most D possible distributions are added to the inventory.
A request uses the distribution at the first step assigning it.
-/

namespace DSA.Parameters.Trial.Witness
open Address Reserve Time Finset

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {y : ι → ℚ} (h : T.Witness y)

theorem weight_choices (a : T.State y) (keep : Ranked ι → Bool) (fs : List (Frame D))
    (L : Balance D) : ∃ B : Finset (Shared D → ℚ), B.card ≤ fs.length * D ∧
      ∀ q, keep q → ¬T.survivors y a keep fs q → h.weightAt a keep fs L q ∈ B := by
  classical
  induction fs generalizing a keep L with
  | nil => exact ⟨∅,by simp,fun _ hk hn => (hn hk).elim⟩
  | cons f fs ih =>
    let b := T.advance y f.depth f.stops a
    let k := T.remain y f a keep
    let M := Reserve.advance (Scales.error (base D)) L (h.bill a keep f)
    obtain ⟨B,hb,hg⟩ := ih b k M
    let C := (univ : Finset (Fin D)).image (share L)
    have hc : C.card ≤ D := card_image_le.trans (by simp)
    refine ⟨B ∪ C,(card_union_le _ _).trans ?_,fun q hk hn => ?_⟩
    · rw [List.length_cons,add_mul,one_mul]
      exact Nat.add_le_add hb hc
    rw [survivors] at hn
    cases he : T.send y f a keep q with
    | none =>
      have hr : k q := by simp [k,remain,hk,he]
      have eq : h.weightAt a keep (f :: fs) L q = h.weightAt b k fs M q := by
        funext c
        rw [weightAt,he,Option.elim_none,zero_add]
      rw [eq]
      exact mem_union_left _ (hg q hr hn)
    | some u =>
      have hr : ¬T.remain y f a keep q := by simp [remain,he]
      have eq : h.weightAt a keep (f :: fs) L q = share L u := by
        funext c
        rw [weightAt,h.weight_off hr,he,Option.elim_some,add_zero]
      rw [eq]
      exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))

variable {h} {a : T.State y} {keep : Ranked ι → Bool} {fs : List (Frame D)}
    {t : ↥T.root.times} {q : Ranked ι} {first : Fin D}

theorem Estimates.valid (he : h.Estimates a keep fs)
    (hf : first.val = 0) (ha : ∀ x, (a.value x).point = .available first)
    (ht : ∀ f ∈ fs, t.val ∈ f.times) (hlen : fs.length ≤ stages D)
    (hq : q ∈ T.rankedAt T.root t.val) (hk : keep q) (hn : ¬ T.survivors y a keep fs q) :
    T.ValidWeights q (h.fraction first a keep fs q) := by
  obtain ⟨hu,hs,hc⟩ := he.fractions hf ha ht hlen hq hk hn
  refine ⟨hu,hs,?_⟩
  rintro (_|c) hp
  · have hs : (1 : ℚ) ≤ base D := by exact_mod_cast base_pos T.large
    rw [scaleOf,mul_one]
    apply ((T.flexible _).mp (ranked_label hq).1).le.trans
    rw [coarse_eq (base_pos T.large),Scales.β]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hs (by decide))
  · exact hc c hp

end DSA.Parameters.Trial.Witness
