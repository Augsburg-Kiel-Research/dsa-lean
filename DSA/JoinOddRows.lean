/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinOddStack

@[expose] public section

/-!
# Width and safety of the two shifted row grids

The left grid uses capacity L+1 in compressed coordinates and the
right grid uses L+3. Rounding down to an even number of unit cells
preserves the capacity inequality since the required width is even.
-/

namespace DSA.Join.Matchings.Order
open Finset Pivot
open scoped Classical

variable {ι : Type} [Fintype ι] {X : Instance ι} {t : ℚ} {d : ι → ℕ} (A : Order X t d)

theorem stream_append {α : Type} (h : α → ℕ) (f : α → Bool) (s u : List α) :
    stream h f (s++u) = stream h f s ++ stream h f u := by simp [stream]

theorem left_waste {x : ℚ} (hx : x ≤ t) : waste (A.mask x false) ≤ 1 := by
  rw [mask,seq,stream_append,even_waste _ _ A.even,odd_inner _ _ A.odd]
  exact A.left _ hx

theorem right_waste {x : ℚ} (hx : t ≤ x) : waste (A.mask x true) ≤ 3 := by
  rw [mask,seq,stream_append,even_waste _ _ A.even,stream_cons,stream_append]
  change waste (false :: (stream (dim d) (testAt X x) (vertices A.odds) ++ [false])) ≤ 3
  rw [← List.cons_append,odd_outer _ _ A.odd]
  exact A.right _ hx

theorem wasted {r : Bool} {i} (hi : i ∈ side X t r) :
    waste (A.mask (sample X r i) r) ≤ bonus r := by
  cases r
  · exact A.left_waste ((last_lt X i).le.trans (Pivot.left.mp hi))
  · exact A.right_waste (Pivot.right.mp hi).le

noncomputable def free (r : Bool) (i : ι) :=
  range ⌊(X.peak+bonus r)/2⌋₊ \ rows (A.mask (sample X r i) r)

theorem enough (hd : X.Integral d) {r : Bool}
    (hs : ∀ i ∈ side X t r, X.height i = 2) {i} (hi : i ∈ side X t r) :
    (present X (side X t r) (sample X r i)).card ≤ (A.free r i).card := by
  let s := A.mask (sample X r i) r
  have he : (present X (side X t r) (sample X r i)).card + (rows s).card ≤
      ⌊(X.peak+bonus r)/2⌋₊ := by
    apply Nat.le_floor
    rw [le_div_iff₀ (by norm_num : (0:ℚ)<2),Nat.cast_add]
    have hu : 2*((rows s).card:ℚ) = (s.count true:ℚ) + waste s := by exact_mod_cast rows_card s
    have hh : (waste s:ℚ) ≤ bonus r := Nat.cast_le.mpr (A.wasted hi)
    have hv : (s.count true : ℚ) = mass X (present X (X.live t) (sample X r i)) :=
      A.mask_count hd _ _
    linarith [side_load hs (sample X r i)]
  have hh := le_card_sdiff (rows s) (range ⌊(X.peak+bonus r)/2⌋₊)
  rw [card_range] at hh
  change _ ≤ (range _ \ rows s).card
  omega

theorem off (hd : X.Integral d) (r : Bool) (x : ℚ) {k : ℕ} (hk : k ∉ rows (A.mask x r))
    (j) (hj : j ∈ X.live t) (ha : X.Active j x) :
    (A.translate r (2*k) : ℚ)+2 ≤ A.bottom j ∨ A.bottom j + X.height j ≤ A.translate r (2*k) := by
  have hp : 0 < d j := by
    have hh := X.pos j
    rw [hd j] at hh
    exact_mod_cast hh
  have hq : 2*k+2 ≤ A.index r j ∨ A.index r j + d j ≤ 2*k := by
    apply row_clear hp _ hk
    exact covered _ _ (A.member r j hj) (by simp [testAt,ha])
  rw [bottom,← A.same_position hd r j hj,hd j]
  rcases hq with hq|hq
  · left
    have hh := A.translate_step r (show 2*k ≤ A.index r j by omega)
    exact_mod_cast (show A.translate r (2*k)+2 ≤ A.translate r (A.index r j) by omega)
  · right
    have hh := A.translate_step r (show A.index r j ≤ 2*k by omega)
    exact_mod_cast (show A.translate r (A.index r j)+d j ≤ A.translate r (2*k) by omega)

theorem palette (hd : X.Integral d) (r : Bool) (hs : ∀ i ∈ side X t r, X.height i = 2) :
    ∃ P : Palette X t (X.peak+3) A.bottom r, ∀ k, P.base k = A.translate r (2*k) := by
  refine ⟨⟨fun k => A.translate r (2*k),A.free r,fun i hi => A.enough hd hs hi,
    fun _ _ _ _ => Nat.cast_nonneg _,?_,?_,?_⟩,fun _ => rfl⟩
  · intro i hi k hk
    have hn : k+1 ≤ ⌊(X.peak+bonus r)/2⌋₊ := mem_range.mp (mem_sdiff.mp hk).1
    have hp : 0 ≤ (X.peak+bonus r)/2 := div_nonneg
      (add_nonneg X.peak_nonneg (Nat.cast_nonneg _)) (by norm_num)
    have hh := (le_div_iff₀ (by norm_num : (0:ℚ)<2)).mp
      ((Nat.cast_le.mpr hn).trans (Nat.floor_le hp))
    have hu : (A.translate r (2*k):ℚ)+bonus r ≤ 2*k+3 := by
      exact_mod_cast A.translate_upper r (2*k)
    rw [hs i hi]
    push_cast at hh
    linarith
  · intro i hi k _ j hj l _ hn
    rw [hs i hi,hs j hj]
    have step {a c : ℕ} (he : a < c) : (A.translate r (2*a):ℚ)+2 ≤ A.translate r (2*c) := by
      have hh := A.translate_step r (show 2*a ≤ 2*c by omega)
      exact_mod_cast (show A.translate r (2*a)+2 ≤ A.translate r (2*c) by omega)
    exact (lt_or_gt_of_ne hn).imp step step
  · intro i hi k hk j hj hm
    rw [hs i hi]
    exact A.off hd r _ (mem_sdiff.mp hk).2 j hj (central hi hj hm)

theorem pass (hd : X.Integral d) (r : Bool) (hs : ∀ i ∈ side X t r, X.height i = 2) :
    ∃ z, Extension X t (X.peak+3) A.bottom r z := by
  obtain ⟨P,_⟩ := A.palette hd r hs
  exact P.extend

end DSA.Join.Matchings.Order

namespace DSA.Join.Pivot

/-- Two orders of the odd central requests (Theorem oddcycles). -/
theorem odd_cycles {ι : Type} [Fintype ι] {X : Instance ι} {t : ℚ} {d : ι → ℕ}
    (hd : X.Integral d) (hs : ∀ i, ¬X.Active i t → X.height i = 2) :
    X.Feasible ((X.peak+3:ℚ):ℝ) := by
  obtain ⟨A⟩ := Matchings.order_exists X t d
  have hh (r : Bool) (i) (hi : i ∈ side X t r) : X.height i = 2 :=
    hs _ (fun h => outside hi (X.mem_live.mpr h))
  obtain ⟨z,hz⟩ := A.pass hd false (hh false)
  obtain ⟨u,hu⟩ := A.pass hd true (hh true)
  exact combine (A.stack hd) hz hu

end DSA.Join.Pivot
