/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupHalve

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}
 {v : Mem} {M x y w c : ℕ} {probe : Cmd}

def bisect (p : Cmd) := zero 38 ▷ set (.lit 39) (reg 9) ▷ narrow p

theorem bisect_spec (hd : Determines B I m probe M x c) (hu : Writes 35 40 m n)
    (hx : x ≤ M) (he : m 9 = M) (hb : M ≤ B) :
    ∃ v, Runs B I (bisect probe) n v (M.size*(c+4)+3) ∧ Writes 35 40 m v ∧ v 38 = x := by
  have hp := (lit (B := B) (I := I) (m := n) 0).assign 38 (Nat.zero_le B)
  have he' : write n 38 0 9 = M :=
    (write_ne (by decide : 9 ≠ 38) ..).trans ((hu 9 (by omega)).trans he)
  have hq := (register (B := B) (I := I) he').assign 39 hb
  have hw := (hu.set 0 (by decide : 35 ≤ 38) (by decide)).set M (by decide : 35 ≤ 39)
    (by decide)
  have h : Bracket x M (write (write n 38 0) 39 M) := by
    constructor <;> simp [write,Function.update,hx]
  obtain ⟨v,hv,hl,hr⟩ := narrow_spec (k := M.size) hd hw h hb
    ((Nat.sub_le ..).trans (show write (write n 38 0) 39 M 39 ≤ M from h.max) |>.trans_lt
      (Nat.lt_size_self M))
  have hs := hp.seq (hq.seq hv)
  exact ⟨v,hs.weaken (by omega),hl,hr⟩

end DSA.RAM.Grouping
