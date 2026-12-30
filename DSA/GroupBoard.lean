/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupOpen

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}

variable {tag : ι ↪ ℕ} {u : ι}

structure Board (s : ℕ) (τ : ℚ) (tag : ι ↪ ℕ) (t : Table ι) (m : Mem)
    : Prop extends Ledger s τ t m where
  unused : ∀ j, t.count ≤ j → t.used j = 0
  rows : ∀ i, m (loc 1 (tag i)) = t.row i

theorem Board.write_tmp (h : Board s τ tag t m) (hj : 1 < j) (hj' : j < 128) (x : ℕ) :
    Board s τ tag t (write m j x) := by
  refine ⟨⟨?_,?_,?_,h.spare⟩,h.unused,?_⟩
  · rw [write_ne (by omega : 0 ≠ j)]
    exact h.cap
  · rw [write_ne (by omega : 1 ≠ j)]
    exact h.count
  · intro l hl
    rw [write_ne (by unfold loc;omega : loc 0 l ≠ j)]
    exact h.used l hl
  · intro i
    rw [write_ne (by unfold loc;omega : loc 1 (tag i) ≠ j)]
    exact h.rows i

variable [DecidableEq ι]

theorem Board.install (h : Board s τ tag t m) (hc : m 3 ≤ t.count)
    (hu : m 4 = tag u) (hz : Code s z (m 2)) :
    Board s τ tag (t.put u (m 3) z) (installed m) := by
  have hn : ∀ j, (t.put u (m 3) z).count ≤ j → (t.put u (m 3) z).used j = 0 := by
    intro l hl
    simp only [Table.put] at hl ⊢
    split_ifs at hl <;> rw [Function.update_of_ne (by omega : l ≠ m 3)] <;>
      exact h.unused l (by omega)
  refine ⟨⟨?_,?_,?_,hn _ le_rfl⟩,hn,?_⟩
  · rw [installed_other _ (by decide : 0 ≠ 1) (by unfold loc;omega) (by unfold loc;omega)
      (by unfold loc;omega)]
    exact h.cap
  · rw [installed_count,h.count];rfl
  · intro l hl
    rw [installed_load,h.count]
    simp only [Table.put] at hl ⊢
    by_cases he : l = m 3
    · subst l
      rw [Function.update_self,ite_eq_left rfl]
      exact (h.used _ hc).add hz
    rw [Function.update_of_ne he,ite_eq_right he]
    split
    · rename_i hnew
      rw [h.unused _ (by omega)]
      exact Code.zero _
    · apply h.used
      split_ifs at hl <;> omega
  · intro i
    rw [installed_tag,hu,h.rows]
    simp [Table.put,Function.update_apply]

def fitOne := firstFit ▷ install

theorem fitOne_spec (I : Words) (h : Board s τ tag t m)
    (hu : m 4 = tag u) (hz : Code s z (m 2)) (hs : 0 < s) (ht : z ≤ τ^18)
    (hb : t.count < B) (ha : m 0 ≤ B) :
    ∃ n, Runs B I fitOne m n (2*t.count+2+5) ∧
      Board s τ tag (t.put u (t.next (τ^18) z) z) n ∧
      ∀ j, 4 ≤ j → (∀ l ≤ t.count+1, j ≠ loc 0 l) → j ≠ loc 1 (tag u) → n j = m j := by
  obtain ⟨hc,hf,_⟩ := Table.next_spec h.spare ht
  let r := t.next (τ^18) z
  let a := write m 3 r
  have ha' : Board s τ tag t a := h.write_tmp (by decide) (by decide) _
  have hx : a 3 = r := write_eq ..
  have hy : a 4 = tag u := (write_ne (by decide : 4 ≠ 3) ..).trans hu
  have hh : Code s z (a 2) := by rw [show a 2 = m 2 from write_ne (by decide) ..];exact hz
  have hr : a 3 ≤ t.count := hx ▸ hc
  have hf' : a (loc 0 (a 3)) + a 2 ≤ B := by
    have hg : a 0 ≤ B := (write_ne (by decide : 0 ≠ 3) m r).trans_le ha
    apply le_trans _ hg
    apply (((ha'.used (a 3) hr).add hh).le ha'.cap hs).mpr
    rw [hx]
    exact hf
  have he := install_spec (m := a) I (by rw [ha'.count]; exact hb) (by rw [ha'.count]; exact hr) hf'
  refine ⟨_,(firstFit_spec I h.toLedger hz hs ht hb.le).seq he,?_,?_⟩
  · rw [← show a 3 = t.next (τ^18) z from hx]
    exact ha'.install hr hy hh
  · intro j hj hw hv
    rw [installed_other _ (by omega : j ≠ 1) (hw _ (by rw [ha'.count]))
      (hw _ (by omega)) (by rw [hy];exact hv)]
    exact write_ne (by omega : j ≠ 3) ..

end DSA.RAM.Grouping
