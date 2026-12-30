/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMHeapCall

@[expose] public section

/-!
# Sorting an array of computed keys

The stable vector sort preserves the caller's variables and earlier
allocations. The resulting vector consists of input positions.
-/
namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
open Exact.VectorSort (Arr indices)
variable {U : ℕ} {key : ℕ → ℕ}

def initSort (upper : E) :=
  set (.lit 98) upper ▷ set (.lit 96) (reg 0 + E.lit 1) ▷ set (.lit 97) (reg 2)

def arrange (upper : E) := initSort upper ▷ VectorSort.sort
def shift : Cmd := set (.lit 0) (reg 0 + reg 2)

def order (d : ℕ) (size upper : E) (body : Cmd) :=
  draw size body ▷ arrange upper ▷ shift ▷ commit d

def orderCost (k U j : ℕ) := tabCost k j + VectorSort.cost k U + 10+3*k

def Keys (t : Mem) (a k : ℕ) (key : ℕ → ℕ) := ∀ i < k, t (a+i) = key i

theorem initSort_spec (hs : Space B m n) (hn : 1+3*k ≤ n) (ht : Draft m t)
    (hk : t 2 = k) (hx : Keys t (m 0+1) k key)
    (he : Term B I t e U) (hu : U ≤ B) (hf : Fit e := by decide) :
    ∃ u, Runs B I (initSort e) t u 3 ∧ Draft m u ∧ u 2 = k ∧
      u 96 = m 0+1 ∧ u 97 = k ∧ u 98 = U ∧ Keys u (m 0+1) k key := by
  let v := write t 98 U
  let w := write v 96 (m 0+1)
  have hh := hs.room
  have hw := hs.start
  have h₁ := he.assign 98 hu hf
  have hv : Draft m v := ht.temp hs _ (by decide)
  have h₂ := ((register (I:=I) (B:=B) hv.pos).add (lit 1)).assign 96 (by omega)
  have h₃ : w 2 = k := (write_ne (by decide) _ _).trans ((write_ne (by decide) _ _).trans hk)
  have h₄ := (register (I:=I) (B:=B) h₃).assign 97 (by omega)
  have hall := h₁.seq (h₂.seq h₄)
  refine ⟨_,hall,((hv.temp hs _ (by decide)).temp hs _ (by decide)),?_,?_,write_eq ..,?_,?_⟩
  · exact (write_ne (by decide) _ _).trans h₃
  · exact (write_ne (by decide) _ _).trans (write_eq ..)
  · exact (write_ne (by decide) _ _).trans ((write_ne (by decide) _ _).trans (write_eq ..))
  · intro i hi
    unfold w v
    rw [write_ne (by omega),write_ne (by omega),write_ne (by omega),hx _ hi]

theorem arrange_spec (hs : Space B m n) (hn : 1+3*k ≤ n) (ht : Draft m t)
    (hk : t 2 = k) (hx : Keys t (m 0+1) k key)
    (he : Term B I t e U) (hu : U ≤ B) (hb : ∀ i < k, key i ≤ U) (hf : Fit e := by decide) :
    ∃ u, Runs B I (arrange e) t u (3+VectorSort.cost k U) ∧ Draft m u ∧ u 2 = k ∧
      Arr u (m 0+1+k) (indices key k U.size) := by
  obtain ⟨v,hv,hd,hsz,ha,hk',hu',hg⟩ := initSort_spec hs hn ht hk hx he hu hf
  have h₀ := hs.start
  have hr := hs.room
  obtain ⟨u,hq,hy,hkeep⟩ := VectorSort.stable_spec I (by omega : k ≤ B) hu ha hk' hu'
    (by omega) hg hb
  refine ⟨u,hv.seq hq,hd.keep ?_,(hkeep 2 (by omega) (by omega)).trans hsz,hy⟩
  intro i hi
  unfold Slot at hi
  have := hs.boundary
  exact hkeep i (by omega) (by omega)

theorem shift_spec (hs : Space B m n) (hn : 1+3*k ≤ n) (ht : Draft m t) (hk : t 2 = k) :
    ∃ u, Runs B I shift t u 1 ∧ Grew (fun _ => False) m u k ∧
      u 2 = k ∧ u 0 = m 0+k ∧ ∀ j, j ≠ 0 → u j = t j := by
  have hh := hs.room
  have h₀ := hs.start
  have he := ((register (I:=I) (B:=B) ht.pos).add (register hk)).assign 0 (by omega)
  refine ⟨_,he,⟨⟨?_,?_⟩,?_,(write_eq ..).le,?_,?_⟩,?_,write_eq ..,fun _ hj => write_ne hj _ _⟩
  · rw [write_eq];omega
  · exact fun _ hi hj => (write_ne (by omega) _ _).trans (ht.same _ hi hj)
  · intro i hi _
    exact (write_ne (by have := hi.1;omega) _ _).trans (ht.vars _ hi)
  · exact (write_ne (by decide) _ _).trans ht.boundary
  · intro i hi
    have := hs.boundary
    exact (write_ne (by omega) _ _).trans (ht.free _ hi)
  · exact (write_ne (by decide) _ _).trans hk

theorem order_spec (h : Term B I m e xs.length)
    (step : ∀ i (hi : i < xs.length), ∀ t, ReadOnly m t → t 1 = i → t 2 = xs.length →
      Fills B I c t xs[i] j)
    (upper : ∀ t, ReadOnly m t → Term B I t f U)
    (hu : U ≤ B) (hk : ∀ i (hi : i < xs.length), xs[i] = key i)
    (hb : ∀ i < xs.length, key i ≤ U)
    (hd : Slot d := by decide) (he : Fit e := by decide) (hf : Fit f := by decide) :
    Produces B I (order d e f c) m (orderCost xs.length U j) (dest d)
      (fun u => Vector u d (indices key xs.length U.size)) := by
  intro hs
  have hn : 1+3*xs.length ≤ orderCost xs.length U j := by unfold orderCost;omega
  obtain ⟨v,hv,hv'⟩ := draw_spec hs (by omega) h step he
  have hkeys : Keys v (m 0+1) xs.length key := fun i hi => (hv'.data _ hi hi).trans (hk _ hi)
  obtain ⟨w,hw,hh,hsz,ha⟩ := arrange_spec hs hn hv'.draft hv'.size hkeys
    (upper v hv'.draft.toReadOnly) hu hb hf
  obtain ⟨t,ht,hg,ht₂,ht₀,heq⟩ := shift_spec (I:=I) hs hn hh hsz
  let ys := indices key xs.length U.size
  have hlen : ys.length = xs.length := (VectorSort.perm _ _ _).length_eq.trans List.length_range
  have hdata : Arr t (t 0+1) ys := by
    intro i hi
    rw [heq _ (by omega),ht₀,show m 0+xs.length+1 = m 0+1+xs.length by omega,ha _ hi]
  have hs' := hs.weaken (show xs.length+(xs.length+1) ≤ _ by omega)
  obtain ⟨u,hu,hg',hx⟩ := seal_spec (I:=I) (hs'.next hg) (Draft.refl t) hd
    (ht₂.trans hlen.symm) (by omega) hdata
  have hall := hv.seq (hw.seq (ht.seq hu))
  refine ⟨_,hall.weaken ?_,(hg.trans hg').weaken (by omega) (by simp),hx⟩
  unfold orderCost tabCost
  omega

end DSA.RAM.UnitHeap
