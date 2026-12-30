/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupSquaring

@[expose] public section

namespace DSA.RAM.Grouping.Bridge
open Exact Exact.Term AuxCatalogue
open scoped DSA.RAM.Block

variable {B a b k l d i j y x q w : ℕ} {m n t v : Mem} {I : Words}
    {ι : Type} {D : AuxCatalogue.Data ι B} {p : D.Group} {xs : List ι}

open UnitHeap.Multi
variable {c : Cmd}

def ReadHeader (m n : Mem) := ∀ j < 128, j ≠ 51 → n j = m j

theorem ReadHeader.set (h : ReadHeader m n) (x : ℕ) (hi : 128 ≤ i) :
    ReadHeader m (write n i x) :=
  fun _ _ _ => (write_ne (by omega) ..).trans (h _ (by assumption) (by assumption))

theorem ReadHeader.term (h : ReadHeader m n) (B : ℕ) (I : Words) (e : m i = x)
    (hi : i < 128 := by decide) (hu : i ≠ 51 := by decide) : Term B I n (reg i) x :=
  register ((h _ hi hu).trans e)

theorem ReadHeader.positionTerm (h : ReadHeader m n) (I : Words) (hl : Local D xs m l) (d : ℕ) :
    Term B I n (position d) (atVector D.a xs.length d) :=
  ((h.term B I hl.site).add (lit 256)).add ((lit d).mul ((h.term B I hl.count).add (lit 1)))

def enter :=
  set (.lit 128) (position 0) ▷ set (.lit 129) (position 1) ▷ set (.lit 130) (reg 17) ▷
  set (.lit 220) (position 2) ▷ set (.lit 221) (reg 64) ▷ set (.lit 222) (reg 8) ▷
  set (.lit 223) (reg 0) ▷ set (.lit 12) (reg 65) ▷ set (.lit 0) (position 3)

structure Header (D : AuxCatalogue.Data ι B) (k q z : ℕ) (m : Mem) : Prop where
  top : m 0 = startTop D.a k
  boundary : m 12 = B
  first : m 128 = atVector D.a k 0
  last : m 129 = atVector D.a k 1
  count : m 130 = k
  width : m 131 = Bridge.width D q
  scale : m 220 = atVector D.a k 2
  parameter : m 221 = q
  denominator : m 222 = D.s
  target : m 223 = z

theorem enter_spec (I : Words) (hl : Local D xs m l) (g : ReadHeader m n)
    (hf : Fields D m) (hq : m 64 = q) (hb : m 65 = B) (hw : n 131 = width D q)
    (hr : Room D q) :
    ∃ t, Runs B I enter n t 9 ∧ Header D xs.length q (m 0) t ∧
      ∀ j, 256 ≤ j → t j = n j := by
  have hk : xs.length ≤ D.n := by have := hl.range;have := D.len;omega
  have ht := hr.allocate hk
  have hp (j : ℕ) (hj : j ≤ 3) : atVector D.a xs.length j ≤ B := by
    have := Nat.mul_le_mul_right (xs.length+1) hj
    unfold startTop atVector at *
    omega
  have hm := hl.mem
  have h0 := g
  have e0 := (h0.positionTerm I hl 0).assign 128 (hp 0 (by decide))
  have h1 := h0.set (atVector D.a xs.length 0) (by decide : 128 ≤ 128)
  have e1 := (h1.positionTerm I hl 1).assign 129 (hp 1 (by decide))
  have h2 := h1.set (atVector D.a xs.length 1) (by decide : 128 ≤ 129)
  have e2 := (h2.term B I hl.count).assign 130 (hl.count ▸ hm 17)
  have h3 := h2.set (xs.length) (by decide : 128 ≤ 130)
  have e3 := (h3.positionTerm I hl 2).assign 220 (hp 2 (by decide))
  have h4 := h3.set (atVector D.a xs.length 2) (by decide : 128 ≤ 220)
  have e4 := (h4.term B I hq).assign 221 (hq ▸ hm 64)
  have h5 := h4.set (q) (by decide : 128 ≤ 221)
  have e5 := (h5.term B I hf.scale).assign 222 (D.high)
  have h6 := h5.set (D.s) (by decide : 128 ≤ 222)
  have e6 := (h6.term B I (rfl : m 0 = m 0)).assign 223 (hm 0)
  have h7 := h6.set (m 0) (by decide : 128 ≤ 223)
  have e7 := (h7.term B I hb).assign 12 (le_rfl)
  have h8 : Term B I (write (write (write (write (write (write (write (write n 128
      (atVector D.a xs.length 0)) 129 (atVector D.a xs.length 1)) 130 xs.length)
      220 (atVector D.a xs.length 2)) 221 q) 222 D.s) 223 (m 0)) 12 B)
      (position 3) (atVector D.a xs.length 3) := by
    exact ((register ((write_ne (by decide : 96 ≠ 12) ..).trans ((h7 _ (by decide) (by decide)).trans hl.site))).add
      (lit 256)).add ((lit 3).mul ((register ((write_ne (by decide : 17 ≠ 12) ..).trans
        ((h7 _ (by decide) (by decide)).trans hl.count))).add (lit 1)))
  have e8 := h8.assign 0 (hp 3 (by decide))
  have hu := e0.seq (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq e8)))))))
  refine ⟨_,hu,?_,?_⟩
  · constructor <;> simp [write,Function.update,hw,startTop]
  · intro j hj
    rw [write_ne (by omega : j ≠ 0)]
    rw [write_ne (by omega : j ≠ 12)]
    rw [write_ne (by omega : j ≠ 223)]
    rw [write_ne (by omega : j ≠ 222)]
    rw [write_ne (by omega : j ≠ 221)]
    rw [write_ne (by omega : j ≠ 220)]
    rw [write_ne (by omega : j ≠ 130)]
    rw [write_ne (by omega : j ≠ 129)]
    rw [write_ne (by omega : j ≠ 128)]

end DSA.RAM.Grouping.Bridge
