/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMTranslateOp

@[expose] public section

/-!
# Lifting a whole block with control flow

The induction applies also to nonterminating source code whenever
a particular execution of the block has a finite derivation.
-/
namespace DSA.RAM.Embed
open Block Exact
open scoped DSA.RAM.Block
variable {B a b n k j : ℕ} {I J : Input} {s u v : Source} {t w : Target} {m : Mem}
   {ls : List ℕ} {x : ℤ} {r p : SrcReg}

def liftTest (p : Test 12) : Test 32 := ⟨p.op,dst p.a,dst p.b⟩

def liftBlock : Block 12 → Cmd
  | .skip => .skip
  | .atom op => liftOp op
  | .seq a b => liftBlock a ▷ liftBlock b
  | .cond p a b => .cond (liftTest p) (liftBlock a) (liftBlock b)
  | .loop p a => .loop (liftTest p) (liftBlock a)

theorem Holds.test (h : Holds m s ls t) (p : Test 12) :
    (liftTest p).eval t = p.eval s ∧ (liftTest p).cost t = p.cost s := by
  simp [Test.eval,Test.cost,liftTest,h.reg]

theorem simulated {c : Block 12} (hl : Layout B I m) (h : Exec I c s u n) (J : Input) :
    Sim B J m (liftBlock c) s u n := by
  induction h with
  | skip s => exact Sim.unchanged (fun t _ hs => ⟨t,Exec.skip _,hs,rfl⟩) rfl
  | atom hp h => exact sim_op hl _ hp h
  | weaken _ hn ih => exact ih.weaken hn
  | seq _ _ h₁ h₂ =>
    intro t ls hs hn hk
    obtain ⟨w,ws,he,hw,ho,ha,hb,hc⟩ := h₁ t ls hs (by omega) (by omega)
    obtain ⟨v,vs,hf,hv,hv',hd,hh,hi⟩ := h₂ w ws hw (by omega) (by omega)
    rw [mul_add]
    exact ⟨v,vs,he.seq hf,hv,hv'.trans ho,by omega,by omega,by omega⟩
  | @yes p a b s u n ht _ ih =>
    intro t ls hs hn hk
    obtain ⟨w,ws,he,hw,ho,ha,hb,hc⟩ := ih t ls hs (by omega) (by omega)
    obtain ⟨hv,hh⟩ := hs.test p
    refine ⟨w,ws,(Exec.yes (hv.trans ht) he).weaken ?_,hw,ho,by omega,by omega,by omega⟩
    rw [hh,mul_add,mul_add,mul_one]
    have := scale B (p.cost s)
    have := density_pos B
    omega
  | @no p a b s u n ht _ ih =>
    intro t ls hs hn hk
    obtain ⟨w,ws,he,hw,ho,ha,hb,hc⟩ := ih t ls hs (by omega) (by omega)
    obtain ⟨hv,hh⟩ := hs.test p
    refine ⟨w,ws,(Exec.no (hv.trans ht) he).weaken ?_,hw,ho,by omega,by omega,by omega⟩
    rw [hh,mul_add]
    exact Nat.add_le_add_right (scale B _) _
  | @done p a s ht =>
    intro t ls hs _ _
    obtain ⟨hv,hh⟩ := hs.test p
    exact ⟨t,ls,(Exec.done (hv.trans ht)).weaken (hh.le.trans (scale B _)),hs,rfl,
      by omega,by omega,by omega⟩
  | @more p a s u v n k ht _ _ h₁ h₂ =>
    intro t ls hs hn hk
    obtain ⟨w,ws,he,hw,ho,ha,hb,hc⟩ := h₁ t ls hs (by omega) (by omega)
    obtain ⟨q,qs,hf,hq,hq',hd,hh,hi⟩ := h₂ w ws hw (by omega) (by omega)
    obtain ⟨hv,hg⟩ := hs.test p
    refine ⟨q,qs,(Exec.more (hv.trans ht) he hf).weaken ?_,hq,hq'.trans ho,
      by omega,by omega,by omega⟩
    rw [hg,mul_add,mul_add,mul_add,mul_one]
    have := scale B (p.cost s)
    have := density_pos B
    omega

end DSA.RAM.Embed
