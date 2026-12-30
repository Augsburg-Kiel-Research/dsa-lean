/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMArena

@[expose] public section

/-!
# Sealing a vector after a scan

A draft can use the unused tail of the heap without changing
existing variables. The final three instructions store the length,
initialize the target variable and advance the allocation pointer.
-/
namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
open Exact.VectorSort (Arr)

structure Draft (m t : Mem) : Prop extends ReadOnly m t where
  pos : t 0 = m 0
  boundary : t 12 = m 12
  free : ∀ i, m 12 ≤ i → t i = m i

theorem Draft.refl (m : Mem) : Draft m m :=
  ⟨ReadOnly.refl _,rfl,rfl,fun _ _ => rfl⟩

theorem Draft.keep (h : Draft m t) (h' : ∀ i, (i = 0 ∨ i = 12 ∨ Slot i ∨
    (256 ≤ i ∧ i < m 0) ∨ m 12 ≤ i) → u i = t i) : Draft m u := by
  have he := (h' 0 (.inl rfl)).trans h.pos
  exact ⟨⟨⟨he.ge,fun i hi hj => (h' _ (.inr (.inr (.inr (.inl ⟨hi,hj⟩))))).trans
    (h.same _ hi hj)⟩,fun i hi => (h' _ (.inr (.inr (.inl hi)))).trans (h.vars _ hi)⟩,
    he,(h' _ (.inr (.inl rfl))).trans h.boundary,
    fun i hi => (h' _ (.inr (.inr (.inr (.inr hi))))).trans (h.free _ hi)⟩

theorem Draft.write (h : Draft m t) (y : ℕ) (hi : i < m 12)
    (hj : (0 < i ∧ i < 128 ∧ i ≠ 12) ∨ (256 ≤ i ∧ m 0 ≤ i)) :
    Draft m (Exact.write t i y) := by
  apply h.keep
  intro j hp
  unfold Slot at hp
  exact write_ne (by omega) _ _

theorem Draft.temp (h : Draft m t) (hs : Space B m n) (y : ℕ)
    (hi : 0 < i ∧ i < 128 ∧ i ≠ 12) : Draft m (Exact.write t i y) := by
  apply h.write _ _ (.inl hi)
  have := hs.start
  have := hs.room
  rw [hs.boundary]
  omega

def commit (d : ℕ) := set (reg 0) (reg 2) ▷ set (.lit d) (reg 0) ▷
  set (.lit 0) (reg 0 + E.lit 1 + reg 2)

def finish (t : Mem) (d n : ℕ) :=
  write (write (write t (t 0) n) d (t 0)) 0 (t 0+1+n)

theorem seal_run (hs : Space B m n) (ht : Draft m t) (hd : Slot d)
    (hx : t 2 = x) (hn : x+1 ≤ n) :
    Runs B I (commit d) t (finish t d x) 3 := by
  have h₀ : 256 ≤ t 0 := by rw [ht.pos];exact hs.start
  have hb : t 0 + n ≤ B := by rw [ht.pos];exact hs.room
  have h₁ := hd.1
  let v := write t (t 0) x
  let w := write v d (t 0)
  have hv : v 0 = t 0 := write_ne (by omega) _ _
  have hw : w 0 = t 0 := (write_ne (by omega) _ _).trans hv
  have hw' : w 2 = x := (write_ne (by omega) _ _).trans ((write_ne (by omega) _ _).trans hx)
  have q₁ := (register (m:=t) (I:=I) (rfl : t 0 = t 0)).save (register hx) (by omega : x ≤ B)
  have q₂ := (register (I:=I) hv).assign d (by omega : t 0 ≤ B) (by decide) hd.fit
  have q₃ := (((register (I:=I) hw).add (lit 1)).add (register hw')).assign 0
    (by omega : t 0+1+x ≤ B)
  have q₄ := q₁.seq (q₂.seq q₃)
  exact q₄

theorem seal_spec (hs : Space B m n) (ht : Draft m t) (hd : Slot d)
    (hx : t 2 = xs.length) (hn : xs.length+1 ≤ n)
    (ha : Arr t (m 0+1) xs) :
    ∃ u, Runs B I (commit d) t u 3 ∧ Grew (dest d) m u n ∧ Vector u d xs := by
  have h₀ := hs.start
  have hb : m 0+n ≤ m 12 := by rw [hs.boundary];exact hs.room
  have h₁ := hd.1
  have h₂ := hd.2
  have he := seal_run (I:=I) hs ht hd hx hn
  let w := write (write t (m 0) xs.length) d (m 0)
  let u := write w 0 (m 0+1+xs.length)
  have hu : finish t d xs.length = u := by unfold finish;rw [ht.pos]
  rw [hu] at he
  have hout : u 0 = m 0+1+xs.length := write_eq ..
  have hd' : u d = m 0 := by unfold u w;rw [write_ne (by omega),write_eq]
  refine ⟨u,he,⟨⟨by omega,?_⟩,?_,by omega,?_,?_⟩,hd,?_⟩
  · intro j hj hk
    unfold u w
    rw [write_ne (by omega),write_ne (by omega),write_ne (by omega),ht.same j hj hk]
  · intro j hj hk
    unfold dest at hk
    unfold u w
    have := hj.1
    have := hj.2
    rw [write_ne (by omega),write_ne hk,write_ne (by omega),ht.vars j hj]
  · unfold u w
    rw [write_ne (by decide),write_ne (by omega),write_ne (by omega),ht.boundary]
  · intro j hj
    unfold u w
    rw [write_ne (by omega),write_ne (by omega),write_ne (by omega),ht.free j hj]
  · rw [hd']
    refine ⟨h₀,hout.ge,?_,?_⟩
    · unfold u w
      rw [write_ne (by omega),write_ne (by omega),write_eq]
    · exact ((ha.write _ _ (by omega)).write _ _ (by omega)).write _ _ (by omega)

end DSA.RAM.UnitHeap
