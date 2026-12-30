/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMRestoreRoot

@[expose] public section

namespace DSA.RAM
open Peak.Restore Reduction

variable {n d m : ℕ} [Nonempty (Fin n)] {X : Instance (Fin n)}
    {γ : Type} [Fintype γ] {Y : Instance γ} {ε : ℚ}

/-- Any valid nominal grouping and internal layout suffice. The DP sees
only the ranked nominal integer instance. Its output is the y segment
of the decoder input, which also includes a host vector and offset
pairs. The decoder returns integer bottoms in the original dyadic unit. -/
theorem inverse_integer_ram (he : 0 < ε) (h1 : ε ≤ 1) (hd : 1/ε ≤ d)
    (hc : Box.Compressed (normalized X d) (tolerance d) (selected X d) Y)
    (l : Box.Layout (normalized X d) (tolerance d) (selected X d) Y)
    (id : Labels (normalized X d) (Peak.Restore.degree d) γ ≃ Fin m) :
    let A := projection l id
    let hd' : 0 < d := by exact_mod_cast (one_div_pos.mpr he).trans_le hd
    (∀ (c : Encoding X d A) (U : ℕ), c.Fits U → Combined X ε A hd' c U) ∧
    Combined X ε A hd' (shortCode X A hd') (scaleLimit n d) ∧
    Peak.Restore.width n (Peak.Restore.degree d) (scaleLimit n d) ≤
      128*(n.size+(32768*d)^6+1) := by
  have h := full_packet he hd hc l id
  exact ⟨fun c _ hu => combined he h1 hd h c hu,abbreviated he h1 hd h,short_width _ _⟩

end DSA.RAM
