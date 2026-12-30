/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxMultiFinish
public import DSA.GroupMultiBounds
public import DSA.GroupHull
public import DSA.PeakRAMMultiExport

@[expose] public section

/-!
# Multiheight boxing on the exact RAM

For every denominator, carry unit boxes through the dyadic bands,
maintaining a single host and one numerator for each original job.
After all columns reach their common block height, a single stack
sweep supplies their final rows. Restore the three original input
registers before returning the rational numerators and denominators.
-/
namespace DSA.RAM.UnitHeap.Multi
open Exact
variable {c o z : Cmd}

theorem controller_spec (hc : UnitKernel c) (ho : HullKernel o) (he : Export z)
    (hb : ∀ {B W} (D : Data B W), Bounds D) : Kernel (controller c o z) := by
  intro B W n s q H τ X l r h m ha I
  have hw : (s+n+q+2)^256 ≤ W :=
    (Nat.pow_le_pow_left (by omega : s+n+q+2 ≤ s+n+q+H+2) _).trans ha.width_lower
  let D : Data B W :=
    ⟨n,s,q,τ,X,l,r,h,m 223,ha.ranked,ha.cap,ha.capCode,ha.scaled,ha.nonempty,
      ha.positive,ha.lower,ha.upper,ha.resolution,ha.tiny,ha.load,hw,ha.width_upper⟩
  have hs : Source D m := ⟨ha.left,ha.right,ha.count,ha.width,ha.height,
    ha.parameter,ha.scale,rfl⟩
  have b := hb D
  intro hm
  obtain ⟨t,ht,hg,hy,hr⟩ := controller_aux hc ho he b hs I (hm.weaken b.total)
  exact ⟨t,ht.weaken b.total,(restore_work hg hr).weaken b.total (fun _ h => h),hy⟩

def multi (c : Cmd) := controller c Hull.body exportCode

theorem multi_spec (hc : UnitKernel c) : Kernel (multi c) :=
  controller_spec hc Hull.spec export_spec Data.bounds

end DSA.RAM.UnitHeap.Multi
