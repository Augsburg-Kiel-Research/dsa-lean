/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupArguments

@[expose] public section

namespace DSA.RAM.Grouping.Bridge
open Exact Exact.Term AuxCatalogue
open scoped DSA.RAM.Block

variable {B a b k l d i j y x q w : ℕ} {m n t v : Mem} {I : Words}
    {ι : Type} {D : AuxCatalogue.Data ι B} {p : D.Group} {xs : List ι}

open UnitHeap.Multi
variable {c : Cmd}


/-- Between calls the catalogue can use all of the heap below the scratch
pointer. Above the boundary all memory must remain zero. -/
structure Window (D : AuxCatalogue.Data ι B) (m t : Mem) : Prop where
  low : ∀ i, 256 ≤ i → i < D.a → t i = m i
  high : ∀ i, B ≤ i → t i = m i
  backup : Backed D.a m t

structure Ready (D : AuxCatalogue.Data ι B) (m t : Mem) (k : ℕ) : Prop extends Window D m t where
  addr : t 128 = D.a + 256
  top : D.a + 256 ≤ t 0
  room : t 0 + 3*k ≤ B

def invoke (c : Cmd) := stash ▷ combineWidth ▷ enter ▷ c
def runtime (D : AuxCatalogue.Data ι B) (q k : ℕ) :=
  saveTime k + (11 + (9 + rate q (width D q)*k))

theorem invoke_spec (hc : Kernel c) (r : Suitable D q) (hl : Local D p.members m l)
    (hf : Fields D m) (free : Fresh B m) (hq : m 64 = q) (hb : m 65 = B) (I : Words) :
    ∃ t, Runs B I (invoke c) m t (runtime D q p.members.length) ∧ Ready D m t p.members.length ∧
      Answer p.members.length D.τ (ranked p) t := by
  obtain ⟨u,hu,hs⟩ := stash_spec hl I
  obtain ⟨v,hv,hw,he⟩ := width_spec I r.toRoom hf hs.reads hq
  have hh : ReadHeader m v := fun i hi hi' =>
    (he _ (by omega)).trans (hs.reads.reg _ hi hi')
  obtain ⟨z,hz,ht,hg⟩ := enter_spec I hl hh hf hq hb hw r.toRoom
  have high (i : ℕ) (hi : 256 ≤ i) : z i = u i := (hg _ hi).trans (he _ (by omega))
  obtain ⟨t,hr,gr,ha⟩ := hc (args r hl hf hs ht high) I (space r hl free hs ht high)
  have hk : p.members.length ≤ D.n := by have := D.len;have := hl.range;omega
  have hi : D.a+256 ≤ z 0 := by rw [ht.top];exact afterAt ..
  have hroom := r.extra hk
  have htime := hu.seq (hv.seq (hz.seq hr))
  have same (i) (hj : 256 ≤ i) (hj' : i < D.a+256) : t i = u i :=
    (gr.same i hj (by omega)).trans (high i hj)
  refine ⟨t,htime,⟨⟨?_,?_,hs.stored.keep (fun i a b => same i (r.address.trans a) b)⟩,
    ?_,hi.trans gr.le,?_⟩,ha⟩
  · intro j hj hj'
    exact (same j hj (by omega)).trans (hs.reads _ hj' (by omega))
  · intro j hj
    have := ht.top
    rw [gr.free _ (by rw [ht.boundary];exact hj),high j (by omega),hs.after j (by omega)]
  · rw [gr.vars 128 (by decide) (by unfold UnitHeap.Multi.work;omega),ht.first]
    simp [atVector]
  · have := gr.hi
    rw [ht.top] at this
    omega

end DSA.RAM.Grouping.Bridge
