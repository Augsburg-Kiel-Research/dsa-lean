/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMColumns

@[expose] public section

namespace DSA.RAM.UnitHeap.Multi.Hull
open Exact Exact.Term Box
open scoped DSA.RAM.Block
variable {B a b n k j d i y x W z N : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {X : Instance ℕ} {l r : ℕ → ℕ}
   {ps : Fast.Located ℕ} {q : ℕ → ℕ}


/- A draft array initialized to a fixed value and then updated at random
addresses. The invariant concerns the mathematical contents of the array
and the number of records processed so far. -/

def cell (a : E) := reg 0 + E.lit 1 + a

def change (s g bound : E) (cmd : Cmd) (d : ℕ) :=
  draw s (put g) ▷ scan 1 bound cmd ▷ commit d

def fee (n k : ℕ) := 3*n+4*k+10

structure Changing (m : Mem) (n i : ℕ) (P : ℕ → (ℕ → ℕ) → Prop) (t : Mem) : Prop where
  draft : Draft m t
  cursor : t 1 = i
  count : t 2 = n
  table : ∃ q, P i q ∧ ∀ j < n, t (m 0+1+j) = q j

variable {P : ℕ → (ℕ → ℕ) → Prop} {g : E} {cmd : Cmd}

theorem init_spec (h : Space B m (fee n k)) (hs : Term B I m e n)
    (hg : ∀ t, ReadOnly m t → Term B I t g z) (hz : z ≤ B) (hp : P 0 (fun _ => z))
    (fe : Fit e := by decide) (fg : Fit g := by decide) :
    ∃ t, Runs B I (draw e (put g)) m t (1+(1+(n*(1+1+1)+1))) ∧
      Changing m n 0 P (write t 1 0) := by
  let vs := fields n fun _ => z
  have hl : vs.length = n := by simp [vs,fields]
  have hi : Term B I m e vs.length := hs.eq hl.symm
  have step (i : ℕ) (hj : i < vs.length) (u) (hu : ReadOnly m u) (_ : u 1 = i)
      (_ : u 2 = vs.length) : Fills B I (put g) u vs[i] 1 := by
    simp only [vs,fields,List.getElem_map]
    exact fill (hg u hu) hz fg
  obtain ⟨t,ht,hr⟩ := draw_spec h (by unfold fee;omega) hi step fe
  rw [hl] at ht
  refine ⟨_,ht,hr.draft.temp h _ (by decide),write_eq ..,
    (write_ne (by decide) _ _).trans (hr.size.trans hl),_,hp,?_⟩
  intro j hj
  have := h.start
  rw [write_ne (by omega),hr.data j (by omega) (by omega)]
  simp [vs,fields]

/-- Every step changes one cell. The key may occur again in a later record. -/
theorem change_spec (hs : Term B I m e n)
    (hg : ∀ t, ReadOnly m t → Term B I t g z) (hz : z ≤ B) (hp : P 0 (fun _ => z))
    (hb : ∀ t, ReadOnly m t → Term B I t f k)
    (step : ∀ i < k, ∀ t, ReadOnly m t → t 1 = i → ∀ q, P i q →
      (∀ j < n, t (t 0+1+j) = q j) →
      ∃ j y, j < n ∧ Runs B I cmd t (write t (t 0+1+j) y) 2 ∧ P (i+1) (Function.update q j y))
    (hd : Slot d := by decide) (fe : Fit e := by decide) (fg : Fit g := by decide)
    (ff : Fit f := by decide) :
    Produces B I (change e g f cmd d) m (fee n k) (dest d)
      (fun u => ∃ q, P k q ∧ Vector u d (fields n q)) := by
  intro h
  have hlo := h.start
  have hhi := h.room
  unfold fee at hhi
  obtain ⟨t,ht,hr⟩ := init_spec h hs hg hz hp fe fg
  have body (i) (hi : i < k) (v) (hv : Changing m n i P v) :
      ∃ w, Runs B I cmd v w 2 ∧ w 1 = i ∧ Changing m n (i+1) P (write w 1 (i+1)) := by
    obtain ⟨q,hq,htab⟩ := hv.table
    obtain ⟨j,y,hj,hc,hq'⟩ := step i hi v hv.draft.toReadOnly hv.cursor q hq (by
      rw [hv.draft.pos];exact htab)
    rw [hv.draft.pos] at hc
    have hu := hv.draft.write y (i:=m 0+1+j) (by rw [h.boundary];omega) (.inr (by omega))
    refine ⟨_,hc,(write_ne (by omega) _ _).trans hv.cursor,hu.temp h _ (by decide),write_eq ..,
      (write_ne (by decide) _ _).trans ((write_ne (by omega) _ _).trans hv.count),_,hq',?_⟩
    intro l hl
    rw [write_ne (by omega)]
    by_cases he : l = j
    · subst l;rw [write_eq,Function.update_self]
    rw [write_ne (by omega),htab l hl,Function.update_of_ne he]
  obtain ⟨v,hv,hw⟩ := scanning (fun i => Changing m n i P)
    (fun _ _ _ a => ⟨a.cursor,hb _ a.draft.toReadOnly⟩) (by omega : k ≤ B) body hr (fb:=ff)
  obtain ⟨q,hq,htab⟩ := hw.table
  have hl : (fields n q).length = n := by simp [fields]
  obtain ⟨u,hu,hu',hvec⟩ := seal_spec (I:=I) h hw.draft hd (hw.count.trans hl.symm)
    (by unfold fee;omega) (by intro j hj; simpa [fields] using htab j (by omega))
  exact ⟨u,(ht.seq (hv.seq hu)).weaken (by unfold fee;omega),hu',_,hq,hvec⟩

end DSA.RAM.UnitHeap.Multi.Hull
