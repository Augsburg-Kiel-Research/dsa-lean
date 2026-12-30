/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireQuery
public import DSA.Hardness.WireTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace DSA.Hardness.Wire
open Turing.MultiTapeTM ComputableInPolyTime

abbrev encBinaryJob := encProd encNat (encProd encNat encNat)
abbrev encQuery := encProd encNat (encProd encNat (encList encBinaryJob))

end DSA.Hardness.Wire
