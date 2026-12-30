/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinStackTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt

@[expose] public section

/-!
# One common slot on binary tapes

Both outside heights and the chosen slot can be rational. The
group width uses a binary integer square root of the floored
ratio. The proof covers empty sides and the empty table.
-/

namespace DSA.Join.Pivot.Sparse
open Machine
open Machine.Boxing (Item itemCode item)
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def packed {n : ℕ} (X : Instance (Fin n)) (H : ℚ) (ys : List ℚ) :=
  ∃ z : Fin n → ℚ, ys = List.ofFn z ∧ X.Fits (fun i => (z i : ℝ)) H

theorem full (n : ℕ) : Complete (List.finRange n) :=
  ⟨List.nodup_finRange _,fun _ => List.mem_finRange _⟩

theorem input_items {n : ℕ} (X : Instance (Fin n)) :
    (rows X).zipIdx = (List.finRange n).map (item X Naming.label) := by
  apply List.ext_getElem (by simp [rows])
  intro i hi hj
  simp [rows,item]
  rfl

theorem width_time : ComputableInPolyTime (fun p : ℚ × ℚ => width p.1 p.2)
    (encProd encRat encRat) encRat := by
  have hn := binary_sqrt.comp (Boxing.floor_time.comp rat_div)
  exact rat_mul' (rat_add' (rat_natCast.comp hn) (const 1)) (snd _ _)

theorem max_time : ComputableInPolyTime (fun p : ℚ × ℚ => max p.1 p.2)
    (encProd encRat encRat) encRat := by
  have h := ite_decide (rat_le' (fst encRat encRat) (snd encRat encRat)) (snd _ _) (fst _ _)
  exact h.of_enc_eq (by intro x; simp [max_def])

abbrev Data := ℚ × ℚ × ℚ × List Row
abbrev dataCode := encProd encRat (encProd encRat (encProd encRat (encList rowCode)))

def limit (L b c : ℚ) := L + 4*width L (max b c) + 5*max b c

def parameters (p : Data) :=
  let L := peak p.2.2.2
  let b := p.2.1
  let c := p.2.2.1
  (p.1,width L (max b c),b,c,limit L b c,p.2.2.2.zipIdx)

def one (p : Data) := standard (parameters p)

theorem parameters_time : ComputableInPolyTime parameters dataCode standardCode := by
  have hp := id' (encIn := dataCode)
  have hx := hp.snd'.snd'.snd'
  have hl := peak_time.comp hx
  have hb := hp.snd'.fst'
  have hc := hp.snd'.snd'.fst'
  have hm := max_time.comp (hb.prod hc)
  have hw := width_time.comp (hl.prod hm)
  have hh := rat_add' (rat_add' hl (rat_mul' (const 4) hw)) (rat_mul' (const 5) hm)
  exact hp.fst'.prod (hw.prod (hb.prod (hc.prod (hh.prod ((zipIdx rowCode).comp hx)))))

theorem one_time : ComputableInPolyTime one dataCode outputCode :=
  standard_time.comp parameters_time

variable {n : ℕ} {X : Instance (Fin n)} {t b c : ℚ}

set_option maxHeartbeats 600000 in
theorem one_spec (hb : 0 < b) (hc : 0 < c)
    (hl : ∀ i ∈ side X t false, X.height i = b)
    (hr : ∀ i ∈ side X t true, X.height i = c) :
    packed X (limit X.peak b c) (one (t,b,c,rows X)) := by
  obtain ⟨hw,hu,_⟩ := width_ok X.peak_nonneg (show 0 < max b c from lt_max_of_lt_left hb)
  have hs := (mul_le_mul_of_nonneg_left (le_max_right b c) X.peak_nonneg).trans hu
  obtain ⟨z,hz,hf⟩ := standard_plan hb hc hw hs hl hr (H := limit X.peak b c) le_rfl (full n)
  refine ⟨z,?_,hf⟩
  simp only [one,parameters,peak_eq,input_items,standard]
  rw [hz,List.finRange,List.map_ofFn]
  rfl

/-- Lemma onepivot, including its two-height variant. -/
theorem onepivot :
    ComputableInPolyTime one dataCode outputCode ∧
    ∀ {n : ℕ} (X : Instance (Fin n)) {t b c : ℚ}, 0 < b → 0 < c →
      (∀ i ∈ side X t false, X.height i = b) →
      (∀ i ∈ side X t true, X.height i = c) →
      let B := max b c
      ∃ w : ℚ, (w-B)^2 ≤ X.peak*B ∧
        packed X (X.peak+4*w+5*B) (one (t,b,c,rows X)) := by
  refine ⟨one_time,?_⟩
  intro n X t b c hb hc hl hr
  exact ⟨width X.peak (max b c),(width_ok X.peak_nonneg (lt_max_of_lt_left hb)).2.2,
    one_spec hb hc hl hr⟩

end DSA.Join.Pivot.Sparse
