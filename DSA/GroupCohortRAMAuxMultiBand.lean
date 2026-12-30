/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxMultiExpand

@[expose] public section

namespace DSA.RAM.UnitHeap.Multi
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B W n i j k d a x y w : ℕ} {D : Data B W} {P A : Pool W}
    {S T : ℕ → Prop} {m t u : Mem} {I : Words} {f g : ℕ → ℕ} {e : E}
    {c o z : Cmd} {xs ys : List ℕ}


open Box (UnitBoxes)
open Box.Fast (LocatedCorrect groups)
local instance du (i : ℕ) : Decidable (unitWork i) := by unfold unitWork; infer_instance
local instance dh (i : ℕ) : Decidable (hullWork i) := by unfold hullWork; infer_instance

def bandWork (i : ℕ) := preparing i ∨ (200 ≤ i ∧ i ≤ 204)
instance (i : ℕ) : Decidable (bandWork i) := by unfold bandWork;infer_instance

/-- State at the head of the inner loop. -/
def Slide (D : Data B W) (k j : ℕ) (m : Mem) :=
  ∃ P, Cycle D k j P m ∧ Column D k j P

def runBand (c o : Cmd) := set (.lit 204) (reg 204 - E.lit 1) ▷ prepare ▷ c ▷ o ▷ expand

theorem grouped_spec (v : ActiveBand D k j P) (h : UnitData D P k j m)
    (hg : Grew unitWork m t w)
    {ps : Box.Fast.Located ℕ}
    (hc : LocatedCorrect (P.deck.add D.jobs).X (Data.rows k j) ps)
    (hb : UnitBoxes (P.deck.add D.jobs).X (Data.rows k j) (D.strips j)
      (D.feed P k j) (groups ps))
    (hv : Vector t 135 (unitCode 1 ps)) (hn : t 136 = ps.length) :
    Grouped B W (P.deck.size + D.n) (Data.rows k j)
      (P.deck.add D.jobs).X (P.deck.add D.jobs).l (P.deck.add D.jobs).r
      (D.feed P k j) ps t :=
  ⟨h.toInput.preserve hg (by unfold unitWork;omega),hv,hn,h.labelsOK,h.nodup,hc,
    fun _ hi => (hb.room _ hi).1,hb.perm,v.rows.2.trans v.b.param,D.width_upper,v.b.wide⟩

theorem payBand {a b d e f g : ℕ} (h : a+(b+(d+a)) ≤ e) (h₁ : f ≤ b) (h₂ : g ≤ d)
    (ha : 2 ≤ a) : a ≤ e - 1 - a/2 - f - g := by omega

theorem runBand_spec (hc : UnitKernel c) (ho : HullKernel o)
    (v : ActiveBand D k j P) (h : Cycle D k (j+1) P m) (I : Words) :
    Produces B I (runBand c o) m D.bandCost bandWork (Slide D k j) := by
  have hcst := v.b.call v.lower v.upper v.band
  have hj := (register (B:=B) (I:=I) h.band).sub (lit 1) (by omega)
  refine (scalar (d:=204) (hj.eq (Nat.add_sub_cancel j 1))
    (v.band.le.trans v.b.jb)).step (by unfold dest bandWork;omega)
    (by unfold Data.fee at hcst;omega) ?_
  intro t ht hb
  have h₁ : Cycle D k j P t := ⟨h.ready.keep ht (by unfold dest;omega),
    h.state.keep ht (by unfold dest;omega),hb,ht.reg h.col⟩
  refine (prepare_spec v h₁ I).step (fun _ hg => .inl hg)
    (by unfold Data.fee at hcst ⊢;omega) ?_
  intro u hu hx
  have h₂ := h₁.keep hu (by unfold preparing scratch;omega)
  have he := hc hx.1 I
  have hc₁ := Nat.mul_le_mul_left (unitRate W (Data.rows k j) (D.strips j))
    (Nat.add_le_add_right v.length 1)
  refine he.step (by unfold unitWork bandWork preparing scratch;omega)
    (by unfold Data.fee at hcst ⊢;omega) ?_
  intro z hz hy
  obtain ⟨ps,hl,hb,hv,hn⟩ := hy
  have h₃ := h₂.keep hz (by unfold unitWork;omega)
  have hh := grouped_spec v hx.1 hz hl hb hv hn
  have hc₂ : hullCost W (P.deck.size+D.n) ≤ hullCost W (2*D.n) :=
    Nat.mul_le_mul_left _ (by have := v.size;omega)
  refine (ho hh I).step (by unfold hullWork bandWork preparing scratch;omega)
    (by unfold Data.fee at hcst ⊢;omega) ?_
  intro y hg hy
  obtain ⟨Y,l,r,f,row,hr,hl',hr',hf,ho'⟩ := hy
  have h₄ := h₃.keep hg (by unfold hullWork;omega)
  have hp := v.h.next v.lower v.upper v.band.le hr hb hl
  have hv := (hz.trans hg).vector hx.2 (by decide)
  refine (expand_spec v h₄ (hg.reg hh.count) hv hl' hr' hf ho' hp I).weaken
    (payBand hcst hc₁ hc₂ (by unfold Data.fee;omega)) (by unfold SlotRange bandWork;omega) ?_
  intro s hs hp'
  exact ⟨_,⟨h₄.ready.keep hs (by unfold SlotRange;omega),hp',hs.reg h₄.band,hs.reg h₄.col⟩,hp⟩

def bands (c o : Cmd) := loop (.lit 0) (reg 204) (runBand c o)

theorem bands_spec (hc : UnitKernel c) (ho : HullKernel o) (b : Bounds D)
    (hk : 2*D.p ≤ k) (hu : k < 4*D.p) (hj : j ≤ D.J) (h : Slide D k j m) (I : Words) :
    Produces B I (bands c o) m (j*(D.bandCost + 1)+1) bandWork (Slide D k 0) := by
  induction j generalizing m with
  | zero =>
    have hh := h
    obtain ⟨P,h',_⟩ := h
    exact Produces.stop (lit 0) (register h'.band) le_rfl (by omega) hh
  | succ j ih =>
    obtain ⟨P,h',hp⟩ := h
    have v : ActiveBand D k j P := ⟨b,hp,hk,hu,hj⟩
    refine (runBand_spec hc ho v h' I).cont (j:=j*(D.bandCost+1)+1)
      (lit 0) (register h'.band) (by omega) (fun _ hg => hg) (by rw [Nat.succ_mul];omega) ?_
    exact fun _ _ ht => ih (by omega) ht

end DSA.RAM.UnitHeap.Multi
