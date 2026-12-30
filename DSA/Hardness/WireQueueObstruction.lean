/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireQueueImage
public import DSA.Hardness.WireQueueLimit

@[expose] public section

namespace DSA.Hardness.Wire
namespace QueueSearch
open Turing.MultiTapeTM ComputableInPolyTime Machine Batch


/-!
## Width on the image of the queue reduction

For each polynomial, one instance already fitting at its peak defeats
all positive widths up to the polynomial simultaneously. The test
enumerates widths without having to recognize a sufficient width.
-/

theorem polynomial_obstruction (hyp : NoQP) (c k : ℕ) : Obstruction (limit c k) := by
  obtain ⟨B,j,le⟩ := majorant c k
  by_contra neg
  exact impossible hyp (limit_time c k) (limit_time B j) call_time ok_time
    (fun x hx M hm hM => (bound _ x hx M hm hM).trans (le _))
    (separates_of_no_obstruction neg)

theorem no_polynomial (hyp : NoQP) {N : ℕ → ℕ} (hN : PolyBounded id N) : Obstruction N := by
  obtain ⟨c,k,h⟩ := hN.exists_le
  obtain ⟨x,hx,fit,m,Z,tag,ne,hc,hi,bad,fail⟩ := polynomial_obstruction hyp c k
  exact ⟨x,hx,fit,m,Z,tag,ne,hc,hi,bad,fun M hm hM => fail M hm (hM.trans (h _))⟩

end QueueSearch
end DSA.Hardness.Wire
