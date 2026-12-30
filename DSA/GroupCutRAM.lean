/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupGrid

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}
 {v : Mem} {M x y w c : ℕ} {probe : Cmd} {tag : ι ↪ ℕ} {u : ι} {xs : List ι} {α β p q : ℚ}
variable {g : History ι}

def weigh := set (.lit 35) (reg 9) ▷ query
def cutCode := weigh ▷ branch .less (reg 36) (reg 32) meanTime (bisect query)
def cutCost (M n : ℕ) := 1+(7*n+3)+(1+(M.size*(7*n+3+4)+3))

theorem weigh_spec (I : Words) (h : Changes X tag α xs s w B m)
    (hb : m 9 ≤ B) (hl : ∀ i ∈ xs, event X α i ≤ decode w (m 9)) :
    ∃ n, Runs B I weigh m n (1+(7*xs.length+3)) ∧ Writes 35 40 m n ∧
      Code s (xs.map X.height).sum (n 36) := by
  have hw := (Writes.refl m 35 40).set (m 9) le_rfl (by decide)
  have he := (register (B := B) (I := I) (rfl : m 9 = m 9)).assign 35 hb
  obtain ⟨v,hv,hr,ht⟩ := (h.keep hw).query_spec I
    (p := decode w (m 9)) (by rw [write_eq];exact decode_code h.unit _)
  rw [measured_full hl] at ht
  have hp := he.seq hv
  exact ⟨v,hp,hw.trans (hr.widen (by decide) (by decide)),ht⟩

theorem cutCost_bound (M n : ℕ) : cutCost M n ≤ 16*(n+1)*(M.size+1) := by
  unfold cutCost
  nlinarith [Nat.zero_le (n*M.size)]

variable [DecidableEq ι]

theorem cutCode_spec (I : Words) (h : Changes X tag α g.moving s w B m)
    (hl : Grid w (i+1) α) (hr : Grid w (i+1) β) (hb : Code w β (m 31))
    (hma : m 30 ≤ B) (hmb : m 31 ≤ B) (hm : m 9 ≤ B)
    (he : ∀ j ∈ g.moving, event X α j ≤ decode w (m 9))
    (hn : g.moving.Nodup) (ht : 0 < τ) (hc : Code s τ (m 32))
    (hq : Code s (3*τ/4) (m 33)) :
    ∃ v, Runs B I cutCode m v (cutCost (m 9) g.moving.length) ∧ Writes 35 40 m v ∧
      Code w (pivot X α β τ g) (v 38) := by
  obtain ⟨n,hv,hw,ha⟩ := weigh_spec I h hm he
  have hx := ((register (B := B) (I := I) (rfl : n 36 = n 36)).lt
    (register (hw 32 (by omega)))).congr (ha.lt hc h.scale)
  unfold pivot
  split
  · rename_i hsmall
    obtain ⟨v,hv',hw',hcode⟩ := mean_spec I h hl hr hb hma hmb hw
    have hu := hv.seq (hx.use (d := bisect query) hsmall hv')
    exact ⟨v,hu.weaken (by unfold cutCost;omega),hw',hcode⟩
  · rename_i hlarge
    obtain ⟨v,hv',hw',hcode⟩ := h.find I hn hq (by positivity) (by linarith) hm he hw
    have hu := hv.seq (hx.miss (c := meanTime) hlarge hv')
    exact ⟨v,hu,hw',hcode⟩

theorem pivot_grid (hl : Grid w (i+1) α) (hr : Grid w (i+1) β)
    (he : ∀ j ∈ g.moving, Grid w i (X.start j) ∧ Grid w i (X.stop j))
    (hn : g.moving.Nodup) (ht : 0 < τ) :
    Grid w i (pivot X α β τ g) := by
  unfold pivot
  split
  · exact hl.midpoint hr
  · rename_i hh
    have hx : 3*τ/4 ≤ ∑ j ∈ g.moving.toFinset, X.height j := by
      rw [List.sum_toFinset _ hn]
      linarith
    obtain ⟨⟨j,hj,hj'⟩,_⟩ := threshold_spec (event X α) hn (by positivity) hx
    rw [hj',event]
    exact (by split;exact (he j (List.mem_toFinset.mp hj)).2;exact (he j (List.mem_toFinset.mp hj)).1)

end DSA.RAM.Grouping
