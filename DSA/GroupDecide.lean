/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupQuery

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

open DSA.Box.Auxiliary
variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}
 {v : Mem} {M x y w c : ℕ} {probe : Cmd} {tag : ι ↪ ℕ} {u : ι} {xs : List ι} {α β p q : ℚ}

theorem Changes.event_code (h : Changes X tag α xs s w B m) (hu : u ∈ xs) :
    Code w (event X α u)
      (if X.start u ≤ α then m (loc 4 (tag u)) else m (loc 3 (tag u))) := by
  rw [event]
  split
  · exact h.stop u hu
  · exact h.start u hu

theorem measured_full (he : ∀ i ∈ xs, event X α i ≤ p) :
    measured X α p xs = (xs.map X.height).sum := by
  have hh : xs.filter (fun i => decide (event X α i ≤ p)) = xs :=
    List.filter_eq_self.mpr fun i hi => decide_eq_true (he i hi)
  rw [measured,hh]

variable [DecidableEq ι]

theorem measured_eq (hn : xs.Nodup) (X : Instance ι) (α p : ℚ) :
    measured X α p xs = massAt X xs.toFinset (event X α) p := by
  rw [measured,← List.sum_toFinset _ (hn.filter _)]
  simp [List.toFinset_filter,massAt,through]

theorem Changes.determines (I : Words) (h : Changes X tag α xs s w B m)
    (hn : xs.Nodup) (hc : Code s q (m 33))
    (ht : Crosses X xs.toFinset (event X α) q β) (hb : Code w β x) (M : ℕ) :
    Determines B I m query M x (7*xs.length+3) := by
  intro u hu _
  have hx := decode_code h.unit (u 35)
  obtain ⟨v,hv,he,hcode⟩ := (h.keep hu).query_spec I hx
  refine ⟨v,hv,he,?_⟩
  rw [he 33 (by omega),hu 33 (by omega),hcode.lt hc h.scale,hx.lt hb h.unit,measured_eq hn]
  exact ⟨fun hlt => lt_of_not_ge (fun hge =>
    hlt.not_ge (ht.1.trans (massAt_mono _ _ _ hge))),fun hlt => ht.2 _ hlt⟩

theorem Changes.find (I : Words) (h : Changes X tag α xs s w B m)
    (hn : xs.Nodup) (hc : Code s q (m 33)) (hq : 0 < q)
    (ht : q ≤ (xs.map X.height).sum) (hb : m 9 ≤ B)
    (hl : ∀ i ∈ xs, event X α i ≤ decode w (m 9)) (hr : Writes 35 40 m n) :
    ∃ v, Runs B I (bisect query) n v ((m 9).size*(7*xs.length+3+4)+3) ∧
      Writes 35 40 m v ∧ Code w (threshold X (event X α) q xs) (v 38) := by
  rw [← List.sum_toFinset _ hn] at ht
  obtain ⟨⟨u,hu,he⟩,hcross⟩ := threshold_spec (event X α) hn hq ht
  have hu' := List.mem_toFinset.mp hu
  have hv := h.event_code hu'
  rw [← he] at hv
  have hd := h.determines I hn hc hcross hv (m 9)
  have hmax := (hv.le (decode_code h.unit (m 9)) h.unit).mpr (by rw [he];exact hl u hu')
  obtain ⟨v,hv',hw,hout⟩ := bisect_spec hd hr hmax rfl hb
  refine ⟨v,hv',hw,?_⟩
  rw [hout]
  exact hv

end DSA.RAM.Grouping
