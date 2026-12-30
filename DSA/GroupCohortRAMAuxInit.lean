/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxTape

@[expose] public section

namespace DSA.RAM.Grouping.AuxCatalogue
open Exact Exact.Term
open scoped DSA.RAM.Block
open Box Box.Auxiliary

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v d x y l : ℕ} {xs ys zs : List ι} {b c : ι} {P Q : ℕ → Prop}

variable {p : D.Group} {ps : List D.Group} {a : ι} {z : ℚ} {q rate : ℕ} {cmd : Cmd}


structure Running (D : Data ι B) (m : Mem) (a : ι) (x i : ℕ) (xs : List ι) : Prop where
  number : m 5 = x
  cursor : m 11 = i + xs.length
  row : m 12 = D.r a
  start : Code D.w (D.X.start a) (m 13)
  stop : ∃ z, High D.X (a :: xs) z ∧ Code D.w z (m 14)
  lo : m 16 = i
  count : m 17 = xs.length
  hosts : ∀ b ∈ xs, m (loc 9 (D.tag b)) = x

theorem Running.keep (h : Running D m a x i xs) (v : ℕ) :
    Running D (write m 15 v) a x i xs := by
  constructor
  · rw [write_ne (by decide),h.number]
  · rw [write_ne (by decide),h.cursor]
  · rw [write_ne (by decide),h.row]
  · rw [write_ne (by decide)];exact h.start
  · rw [write_ne (by decide)];exact h.stop
  · rw [write_ne (by decide),h.lo]
  · rw [write_ne (by decide),h.count]
  · intro j hj; rw [write_ne (by unfold loc;omega),h.hosts _ hj]

def init := set (.lit 16) (reg 11) ▷ zero 17 ▷ set (.lit 12) line ▷
  set (.lit 13) left ▷ set (.lit 14) right ▷ on

theorem init_run (I : Words) (h : Tape D m i (a :: ys))
    (ha : a ∈ D.S) (hc : m 11 = i) (hx : m 5 = x) (xs : List ι) :
    ∃ t, Runs B I init m t 6 ∧ Patch D xs x m t ∧
      Running D t a x i [] ∧ t 15 = 1 := by
  have h₁ := (register (B:=B) (I:=I) hc).assign 16 (h.lt.le.trans D.count)
  have he : Patch D xs x m m := Area.refl _ _
  have g₁ := he.scratch i (by decide : 11 ≤ 16 ∧ 16 ≤ 18)
  have h₂ := (lit (B:=B) (I:=I) (m:=write m 16 i) 0).assign 17 (Nat.zero_le B)
  have g₂ := g₁.scratch 0 (by decide : 11 ≤ 17 ∧ 17 ≤ 18)
  let t₂ := write (write m 16 i) 17 0
  have hu : Tape D t₂ i (a :: ys) := (h.tick i (by decide)).tick 0 (by decide)
  have hc₂ : t₂ 11 = i := by simp [t₂,write,hc]
  have h₃ := (hu.line (I:=I) hc₂).assign 12 ((D.rows a ha).trans ((Nat.le_succ _).trans D.cap))
  let t₃ := write t₂ 12 (D.r a)
  have g₃ := g₂.scratch (D.r a) (by decide : 11 ≤ 12 ∧ 12 ≤ 18)
  have hv : Tape D t₃ i (a :: ys) := hu.tick _ (by decide)
  have hc₃ : t₃ 11 = i := by simp [t₃,write,hc₂]
  have h₄ := (hv.past (I:=I) hc₃).assign 13 ((hv.data.beginning a).trans D.max_time)
  let t₄ := write t₃ 13 (t₃ (loc 3 (D.tag a)))
  have g₄ := g₃.scratch (t₃ (loc 3 (D.tag a))) (by decide : 11 ≤ 13 ∧ 13 ≤ 18)
  have hw : Tape D t₄ i (a :: ys) := hv.tick _ (by decide)
  have hc₄ : t₄ 11 = i := by simp [t₄,write,hc₃]
  have h₅ := (hw.future (I:=I) hc₄).assign 14 ((hw.data.ends a).trans D.max_time)
  let t₅ := write t₄ 14 (t₄ (loc 4 (D.tag a)))
  have g₅ : Patch D xs x m t₅ := g₄.scratch _ (by decide)
  have h₆ := (lit (B:=B) (I:=I) (m:=t₅) 1).assign 15 D.one
  have rr := h₁.seq (h₂.seq (h₃.seq (h₄.seq (h₅.seq h₆))))
  have hw' : Running D t₅ a x i [] := by
    refine ⟨?_,?_,?_,?_,⟨D.X.stop a,High.one _ _,?_⟩,?_,?_,by simp⟩
    · simp [t₅,t₄,t₃,t₂,write,hx]
    · simp [t₅,write,hc₄]
    · simp [t₅,t₄,t₃,write]
    · simpa [t₅,t₄,write] using hv.data.start a
    · rw [show t₅ 14 = t₄ (loc 4 (D.tag a)) from write_eq ..];exact hw.data.stop _
    · simp [t₅,t₄,t₃,t₂,write]
    · simp [t₅,t₄,t₃,t₂,write]
  exact ⟨_,rr,g₅.scratch _ (by decide),hw'.keep _,write_eq ..⟩

end DSA.RAM.Grouping.AuxCatalogue
