/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupAgreement

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}
 {v : Mem} {M x y w c : ℕ} {probe : Cmd} {tag : ι ↪ ℕ} {u : ι} {xs : List ι} {α β p q : ℚ} {b r e g : ℕ} {ys : List ι} {f : ι → ℕ} {mass : ℕ → ℚ}
variable {history : History ι} {R N : ℕ} {P Q : ℕ → Prop} {rs : List ι}
variable [DecidableEq ι]

theorem stack_partial (I : Words) (hm : Small B m)
    (hk : m 52 = R+1) (hn : m 1 = k) (hr : k ≤ R)
    (h : Stock X tag history.moving f history.mass s (R+1) B m)
    (hc : Code s (τ^18) (m 0)) (hs : 0 < s) (hcol : Column m 15 34 tag history.moving)
    (hg : Feed X s N B tag rs m) (ht : ∀ i, X.height i ≤ τ^18) (hN : N ≤ B)
    (hb : (stack X τ k f history rs).count ≤ R) :
    let t := stack X τ k f history rs
    ∃ n, Runs B I stackCode m n (stackCost R history.moving.length rs.length) ∧
      Area (StackArea R N) m n ∧ n 1 = t.count ∧
      (∀ i ∈ history.moving++rs, n (loc 1 (tag i)) = t.row i) ∧
      (∀ i ∉ rs, n (loc 1 (tag i)) = m (loc 1 (tag i))) := by
  let g (i : ι) := m (loc 1 (tag i))
  have he : ∀ i ∈ history.moving, g i = f i := h.rows
  obtain ⟨hl,hu,hw⟩ := stack_frame X τ k rs he
  have hh : Loads X tag history.moving g history.mass s (R+1) B 15 34 m :=
    ⟨hcol,fun _ _ => rfl,fun i hi => (he i hi).trans_lt (h.bound i hi),
      h.heights,h.short,h.room⟩
  obtain ⟨v,hv,ha,hd⟩ := stackCode_spec I hm hk hn hr h.data hh hc hs
    (fun _ => rfl) hg ht hN (hl.trans_le hb)
  exact ⟨v,hv,ha,hd.count.trans hl,fun i hi => (hd.rows i).trans (hu _ hi),
    fun i hi => (hd.rows i).trans (hw _ hi)⟩

end DSA.RAM.Grouping
