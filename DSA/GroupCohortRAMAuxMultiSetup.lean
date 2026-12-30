/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxMultiTools

@[expose] public section

namespace DSA.RAM.UnitHeap.Multi
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B W n i j k d a x y w : ℕ} {D : Data B W} {P A : Pool W}
    {S T : ℕ → Prop} {m t u : Mem} {I : Words} {f g : ℕ → ℕ} {e : E}
    {c o z : Cmd} {xs ys : List ℕ}


structure Source (D : Data B W) (m : Mem) : Prop where
  left : Vector m 128 (fields D.n D.l)
  right : Vector m 129 (fields D.n D.r)
  count : m 130 = D.n
  width : m 131 = W
  height : Vector m 220 (fields D.n D.h)
  res : m 221 = D.q
  scale : m 222 = D.s
  cap : m 223 = D.cap

def Pinned (m t : Mem) := t 191 = m 128 ∧ t 192 = m 129 ∧ t 193 = m 130

def preserve := copyPtr 128 191 ▷ copyPtr 129 192 ▷ copyPtr 130 193

theorem preserve_spec (h : Source D m) (b : Bounds D) (I : Words) :
    Produces B I preserve m 3 (SlotRange 191 193) (fun u => Saved D u ∧ Pinned m u) := by
  refine (alias_spec (d:=191) h.left B I).step (by unfold SlotRange dest;omega) (by decide) ?_
  intro t ht hx
  refine (alias_spec (d:=192) (ht.vector h.right (by decide)) B I).step
    (by unfold SlotRange dest;omega) (by decide) ?_
  intro u hu hy
  refine (scalar (d:=193) (register (hu.reg (ht.reg h.count))) b.nb).weaken
    (by decide) (by unfold SlotRange dest;omega) ?_
  intro v hv hz
  exact ⟨⟨hv.vector (hu.vector hx.2 (by decide)) (by decide),hv.vector hy.2 (by decide),
    hz,hv.reg (hu.reg (ht.reg h.width)),hv.reg (hu.reg (ht.reg h.scale))⟩,
    hv.reg (hu.reg hx.1),(hv.reg hy.1).trans (ht.vars 129 (by decide) (by decide)),
    hz.trans h.count.symm⟩

def sq (e : E) := e*e
def choose := reg 223 / sq (sq (sq (sq (reg 221))))
def exponent := E.size (reg 195 / entry 220 (reg 1)) - E.lit 1
def denominator := (E.lit 2 * reg 194 * reg 195) /
  (power (entry 196 (reg 1)) * entry 220 (reg 1))
def parameters := set (.lit 194) (E.lit 20 * reg 221) ▷ set (.lit 195) choose
def classify := simple 196 exponent ▷ simple 197 denominator ▷ simple 198 (reg 1)

theorem parameters_spec (b : Bounds D) (hq : m 221 = D.q) (hc : m 223 = D.cap) (I : Words) :
    Produces B I parameters m 2 (SlotRange 194 195) (fun t => t 194 = D.p ∧ t 195 = D.M) := by
  refine (scalar (d:=194) ((lit 20).mul (register hq)) b.pb).step
    (by unfold SlotRange dest;omega) (by decide) ?_
  intro t ht hp
  have sqr {e : E} {x : ℕ} (h : Term B I t e x) : Term B I t (sq e) (x^2) :=
    (h.mul h).eq (pow_two _).symm
  have he := sqr (sqr (sqr (sqr (register (ht.reg hq)))))
  rw [← pow_mul,← pow_mul,← pow_mul] at he
  have hm : Term B I t choose D.M := (register (ht.reg hc)).div he (by have := D.qpos;positivity)
  refine (scalar (d:=195) hm (D.Mle.trans (b.precision.trans b.wb))).weaken (by decide)
    (by unfold SlotRange dest;omega) ?_
  exact fun _ hh he => ⟨hh.reg hp,he⟩

theorem band_spec (b : Bounds D) (hn : m 193 = D.n) (hm : m 195 = D.M)
    (hh : Vector m 220 (fields D.n D.h)) (I : Words) :
    Produces B I (simple 196 exponent) m (tabCost D.n 1) (dest 196)
      (fun t => Vector t 196 (fields D.n D.band)) := by
  refine simple_spec hn ?_ (fun _ hi => (D.band_lt hi).le.trans b.jb)
  intro i hi t ht he
  have hu := (register (ht.reg hm)).div ((ht.vector hh).field he hi) (D.pos hi)
  have ha := Nat.div_pos (D.le_M hi) (D.pos hi)
  have hb : 1 ≤ (D.M/D.h i).size := Nat.lt_size.mpr (by rw [pow_zero];exact ha)
  exact (hu.size.sub (lit 1) hb).eq ((Nat.log2_eq_size_sub_one _).symm.trans (D.band_eq hi))

theorem col_spec (b : Bounds D) (hn : m 193 = D.n) (hm : m 195 = D.M)
    (hp : m 194 = D.p) (hh : Vector m 220 (fields D.n D.h))
    (hb : Vector m 196 (fields D.n D.band)) (I : Words) :
    Produces B I (simple 197 denominator) m (tabCost D.n 1) (dest 197)
      (fun t => Vector t 197 (fields D.n D.col)) := by
  refine simple_spec hn ?_ (fun _ hi => b.kb (D.round hi).2.1.le)
  intro i hi t ht he
  have ha := ((ht.vector hb).field he hi).pow (b.pow (D.band_lt hi).le)
  have hu := ha.mul ((ht.vector hh).field he hi)
  have hv := ((lit (B:=B) (I:=I) 2).mul (register (ht.reg hp))).mul (register (ht.reg hm))
  exact (hv.div hu (Nat.mul_pos (by positivity) (D.pos hi))).eq (D.col_eq hi)


theorem classify_spec (b : Bounds D) (h : Saved D m) (hm : m 195 = D.M)
    (hp : m 194 = D.p) (hh : Vector m 220 (fields D.n D.h)) (I : Words) :
    Produces B I classify m (3*tabCost D.n 1) (SlotRange 196 198) (Ready D) := by
  refine (band_spec b h.count hm hh I).step (by unfold SlotRange dest;omega) (by omega) ?_
  intro t ht hb
  refine (col_spec b (ht.reg h.count) (ht.reg hm) (ht.reg hp)
    (ht.vector hh (by decide)) hb I).step (by unfold SlotRange dest;omega) (by omega) ?_
  intro u hu hc
  have hh := simple_spec (B:=B) (I:=I) (f:=id) (e:=reg 1) (d:=198)
    (hu.reg (ht.reg h.count)) (fun _ _ _ _ he => he)
    (fun _ hi => hi.le.trans b.nb)
  rw [fields,List.map_id] at hh
  refine hh.weaken (by omega) (by unfold SlotRange dest;omega) ?_
  intro v hv hj
  have hg := ht.trans (hu.trans hv)
  exact ⟨⟨hg.vector h.left (by decide),hg.vector h.right (by decide),hg.reg h.count,
    hg.reg h.width,hg.reg h.scale⟩,hg.reg hp,hg.reg hm,
    hv.vector (hu.vector hb (by decide)) (by decide),hv.vector hc (by decide),hj⟩

def setup := preserve ▷ parameters ▷ classify

theorem setup_spec (b : Bounds D) (h : Source D m) (I : Words) :
    Produces B I setup m (D.fee / 2) (SlotRange 191 198)
      (fun t => Ready D t ∧ Pinned m t) := by
  refine (preserve_spec h b I).step (by unfold SlotRange;omega) (by unfold Data.fee;omega) ?_
  intro t ht h₁
  refine (parameters_spec b (ht.reg h.res) (ht.reg h.cap) I).step
    (by unfold SlotRange;omega) (by unfold Data.fee;omega) ?_
  intro u hu h₂
  have hs : Saved D u :=
    ⟨hu.vector h₁.1.left (by decide),hu.vector h₁.1.right (by decide),
      hu.reg h₁.1.count,hu.reg h₁.1.width,hu.reg h₁.1.scale⟩
  refine (classify_spec b hs h₂.2 h₂.1 (hu.vector (ht.vector h.height (by decide))
    (by decide)) I).weaken (by unfold Data.fee tabCost;omega)
    (by unfold SlotRange;omega) ?_
  intro v hv h₃
  have hg := hu.trans hv
  exact ⟨h₃,hg.reg h₁.2.1,hg.reg h₁.2.2.1,hg.reg h₁.2.2.2⟩

end DSA.RAM.UnitHeap.Multi
