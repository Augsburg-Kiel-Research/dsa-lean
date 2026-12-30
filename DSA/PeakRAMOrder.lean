/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMOrderCompact
public import DSA.PeakRAMOrderInteger

@[expose] public section

namespace DSA.RAM
open Peak.Order

/-- Step 1 of Theorem 3 followed by peak normalization and classification.
Starting from the rational endpoint and height streams, the fixed programs
output the signed exponent, the ranks, the peak, the normalized numerators,
and the rounded non-tiny heights. All three parameter words and both sorts
of the chronological endpoints are included in the running time
c · d^25 · (L+1) · (log₂(L+1)+2)^5. -/
theorem compact_stream_ram {n : ℕ} [Nonempty (Fin n)]
    (X : Instance (Fin n)) {ε : ℚ} (he : 0 < ε) : Scaled X ε :=
  scale X he

/-- Step 3 of Theorem 3 with event preparation and peak computation.
The only parameter field in the initial input is zero. The measured
peak K determines the actual input to the optimizer. The time bound
is c · 2^(14(K+1)(size(K)+1)) · (n+1) · (size(n)+1)^4. -/
theorem ranked_integer_ram {n : ℕ} {X : Instance (Fin n)} {h : Fin n → ℕ}
    (hi : X.Integral h) : Optimal (ranked X h 0).input X ⌈X.peak⌉₊ :=
  optimize_ranked hi

end DSA.RAM
