/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxMultiSelect

@[expose] public section

namespace DSA.RAM.UnitHeap.Multi
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B W n i j k d a x y w : ℕ} {D : Data B W} {P A : Pool W}
    {S T : ℕ → Prop} {m t u : Mem} {I : Words} {f g : ℕ → ℕ} {e : E}
    {c o z : Cmd} {xs ys : List ℕ}


def unitInput := paste 200 191 128 ▷ paste 201 192 129 ▷ set (.lit 130) (length 128)

def scratch (i : ℕ) := (128 ≤ i ∧ i ≤ 130) ∨ (132 ≤ i ∧ i ≤ 190) ∨ i = 255
def preparing (i : ℕ) := scratch i ∨ (206 ≤ i ∧ i ≤ 207)

instance (i : ℕ) : Decidable (scratch i) := by unfold scratch;infer_instance
instance (i : ℕ) : Decidable (preparing i) := by unfold preparing;infer_instance

theorem unitInput_spec (v : ActiveBand D k j P) (h : Cycle D k j P m) (I : Words) :
    Produces B I unitInput m (32*(D.n+1)) (SlotRange 128 130)
      (Input B W (P.deck.size + D.n) (P.deck.add D.jobs).X
        (P.deck.add D.jobs).l (P.deck.add D.jobs).r) := by
  have hh := v.size
  have hl := append_spec (d:=128) h.state.left h.ready.left
    (v.b.left P.deck) (v.b.left D.jobs) I
  refine hl.step (by unfold SlotRange dest;omega) (by unfold tabCost;omega) ?_
  intro t ht hx
  have hr := append_spec (d:=129) (ht.vector h.state.right (by decide))
    (ht.vector h.ready.right (by decide)) (v.b.right P.deck) (v.b.right D.jobs) I
  refine hr.step (by unfold SlotRange dest;omega) (by unfold tabCost;omega) ?_
  intro u hu hy
  refine (scalar (d:=130) (field_size (hu.vector hx (by decide))) v.room).weaken
    (by unfold tabCost;omega) (by unfold SlotRange dest;omega) ?_
  intro z hz hc
  exact ⟨⟨hz.vector (hu.vector hx (by decide)) (by decide),hz.vector hy (by decide),hc,
    hz.reg (hu.reg (ht.reg h.ready.width))⟩,(P.deck.add D.jobs).ranked,v.width,v.b.wb,
    (P.deck.add D.jobs).cap⟩

def factors :=
  branch .equal (reg 204) (.lit 0) (set (.lit 132) (reg 205)) (set (.lit 132) (.lit 2)) ▷
  set (.lit 133) (reg 194 * sqE)
where sqE := (reg 204 + E.lit 1) * (reg 204 + E.lit 1)

theorem ActiveBand.rows (v : ActiveBand D k j P) :
    0 < Data.rows k j ∧ Data.rows k j ≤ 4*D.p := by
  have := v.lower;have := v.upper;have := D.ppos
  cases j <;> simp only [Data.rows] <;> omega

theorem ActiveBand.strips (v : ActiveBand D k j P) : D.strips j ≤ B := by
  have := v.b.enough v.lower v.upper v.band (Nat.zero_le _)
  have hz : 0 < D.strips j := Box.accuracy_pos D.ppos j
  have hh := Nat.le_mul_of_pos_left (D.strips j) (Nat.mul_pos v.rows.1 hz)
  have := v.b.wb
  omega

theorem factors_spec (v : ActiveBand D k j P) (h : Cycle D k j P m) (I : Words) :
    Produces B I factors m 3 (SlotRange 132 133)
      (fun t => t 132 = Data.rows k j ∧ t 133 = D.strips j) := by
  have hr : Produces B I
      (branch .equal (reg 204) (.lit 0) (set (.lit 132) (reg 205)) (set (.lit 132) (.lit 2)))
      m (1+1) (dest 132) (fun u => u 132 = Data.rows k j) := by
    refine Produces.branch ((register h.band).equal (lit 0)) ?_ ?_
    · intro he
      subst j
      exact scalar (register h.col) (v.b.kb v.upper.le)
    · intro he
      cases j with
      | zero => contradiction
      | succ j => exact scalar (lit 2) (v.b.kb v.rows.2)
  refine hr.step (by unfold SlotRange dest;omega) (by decide) ?_
  intro u hu hy
  have hx := (register (B:=B) (I:=I) (hu.reg h.band)).add (lit 1)
  have he := (register (hu.reg h.ready.param)).mul ((hx.mul hx).eq (pow_two _).symm)
  refine (scalar (d:=133) he v.strips).weaken (by decide) (by unfold SlotRange dest;omega) ?_
  exact fun _ hh hf => ⟨hh.reg hy,hf⟩

abbrev UnitData (D : Data B W) (P : Pool W) (k j : ℕ) (t : Mem) :=
  UnitArgs B W (P.deck.size+D.n) (Data.rows k j) (D.strips j) (P.deck.add D.jobs).X
    (P.deck.add D.jobs).l (P.deck.add D.jobs).r (D.feed P k j) t

def prepare := children ▷ selected ▷ concat ▷ factors ▷ unitInput

theorem prepare_spec (v : ActiveBand D k j P) (h : Cycle D k j P m) (I : Words) :
    Produces B I prepare m (D.fee / 2) preparing
      (fun t => UnitData D P k j t ∧ Vector t 206 (fields D.n (D.child P k j))) := by
  refine (children_spec v h I).step (by unfold preparing dest;omega)
    (by unfold Data.fee tabCost;omega) ?_
  intro t ht hx
  have h₁ := h.keep ht (by unfold dest;omega)
  refine (selected_spec v h₁ I).step (by unfold preparing dest;omega)
    (by unfold Data.fee keepCost tabCost;omega) ?_
  intro u hu hy
  have h₂ := h₁.keep hu (by unfold dest;omega)
  refine (concat_spec v h₂ hy I).step (by unfold preparing scratch dest;omega)
    (by unfold Data.fee keepCost tabCost;omega) ?_
  intro z hz hw
  have h₃ := h₂.keep hz (by unfold dest;omega)
  refine (factors_spec v h₃ I).step (by unfold preparing scratch SlotRange;omega)
    (by unfold Data.fee keepCost tabCost;omega) ?_
  intro a ha hf
  have h₄ := h₃.keep ha (by unfold SlotRange;omega)
  refine (unitInput_spec v h₄ I).weaken (by unfold Data.fee keepCost tabCost;omega)
    (by unfold preparing scratch SlotRange;omega) ?_
  intro y hg hs
  have labels : Labels D.n (D.fresh k j) := fun _ hi => (D.mem_fresh.mp hi).1
  have hn : (D.fresh k j).Nodup := List.nodup_range.filter _
  exact ⟨⟨hs,hg.reg hf.1,hg.reg hf.2,hg.vector (ha.vector hw (by decide)) (by decide),
    extend_labels labels,extend_nodup _ hn,v.rows.1,Box.accuracy_pos D.ppos _,
    v.b.enough v.lower v.upper v.band v.length,D.width_upper⟩,
    (hu.trans (hz.trans (ha.trans hg))).vector hx (by decide)⟩

end DSA.RAM.UnitHeap.Multi
