/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupScatterResult

@[expose] public section

namespace DSA.RAM.Grouping.Bridge
open Exact Exact.Term AuxCatalogue
open scoped DSA.RAM.Block

variable {B a b k l d i j y x q w : ℕ} {m n t v : Mem} {I : Words}
    {ι : Type} {D : AuxCatalogue.Data ι B} {p : D.Group} {xs : List ι}

open UnitHeap.Multi
variable {c : Cmd}


def serving (c : Cmd) := invoke c ▷ cache ▷ recover ▷ distribute
def charge (D : AuxCatalogue.Data ι B) (q : ℕ) := 3000 + rate q (width D q)

theorem charges (D : AuxCatalogue.Data ι B) (q : ℕ) (hk : 0 < k) :
    runtime D q k + ((3*(3*k)+2) + (1028 + (6*k+4))) ≤ charge D q * k := by
  unfold runtime saveTime charge
  rw [Nat.add_mul]
  omega

/-- Serve one component without assuming that its local request order
coincides with the catalogue order or the order of the returned triples. -/
theorem serving_spec (hc : Kernel c) (r : Suitable D q) (hi : Exact.Valid B I) :
    Serves D I q (charge D q) (serving c) := by
  intro p m l hf hm hfree hq hb hlen h₁ h₂ hids
  have hl : Local D p.members m l := ⟨hm,r.address,hf.base,h₁,h₂,hids,hlen⟩
  obtain ⟨n,hn,hr,zs,num,den,y,hz,hv,hy,he⟩ := invoke_spec hc r hl hf hfree hq hb I
  have hu : Order p zs := hz
  have ht := code_len num den zs
  rw [hu.length] at ht
  obtain ⟨t,hc',hw,h128,h0,ht'⟩ := cache_spec r.address hr hv ht (remains_small hn hi hm) I
  obtain ⟨v,hv',hg⟩ := recover_spec r.address hm hf.base hw h128 h0 hr.top
    (by have := hr.room;omega) ht' I
  have hu' := hn.seq (hc'.seq hv')
  obtain ⟨w,hd,ha,hout⟩ := distribute_spec hl hg ((Nat.le_add_right ..).trans hr.top) hu
    (remains_small hu' hi hm) hi y hy he
  have ht'' := hn.seq (hc'.seq (hv'.seq hd))
  rw [ht,hu.length] at ht''
  exact ⟨_,ht''.weaken (charges D q p.pos),ha,hout⟩

theorem upper (r : Room D q) : charge D q ≤ 3000 + (q + B.size + 2)^256 := by
  unfold charge rate
  have := Nat.size_le_size r.word
  exact Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) _) _

end DSA.RAM.Grouping.Bridge
