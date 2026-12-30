/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMColumns

@[expose] public section

/-!
# Staging a call on an assembled input vector

Slot 255 is the staging slot. It can be reassigned on every
invocation, since earlier vectors are immutable.
-/
namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}
variable {p : Recipe}

def staged (c : Cmd) (d : ℕ) (p : Recipe) (size : E) :=
  make 255 p ▷ call c 255 d size
def stagedCost (p : Recipe) (x n : ℕ) := makeCost p x + callCost n
def changes (d : ℕ) := fun i => dest 255 i ∨ dest d i

theorem staged_spec (h : Describes B I m p xs)
    (he : ∀ t, Grew (dest 255) m t (makeCost p xs.length) → Term B I t e ys.length)
    (hk : ys.length ≤ k)
    (hc : ∀ t, Embed.Layout B (data xs) t → t 15+k ≤ t 12 →
      Runs B I c t (Embed.copy t (words ys)) k)
    (hd : Slot d := by decide) (hf : Fit e := by decide)
    (hl : Fit p.size := by decide) (hp : (p.part (reg 1)).fit = true := by decide) :
    Produces B I (staged c d p e) m (stagedCost p xs.length k)
      (changes d) (fun u => Vector u d ys) := by
  apply (make_spec h (by decide : Slot 255) hl hp).seq
  intro t ht hv
  exact call_spec hv (he t ht) hk hc hd hf

instance (a d : ℕ) : Decidable (dest a d) := by unfold dest;infer_instance
instance (a d : ℕ) : Decidable (changes a d) := by unfold changes;infer_instance

def flags (l r : ℕ → ℕ) (xs ys : List ℕ) :=
  Marks.starts l xs :: ys.flatMap (fun i =>
    [(Marks.status l r i xs).used.toNat,(Marks.status l r i xs).varies.toNat])

theorem flags_length (l r : ℕ → ℕ) (xs ys : List ℕ) :
    (flags l r xs ys).length = 1+2*ys.length := by
  induction ys with
  | nil => rfl
  | cons i ys ih =>
    simp [flags] at ih ⊢
    omega

theorem flags_eq (l r : ℕ → ℕ) (xs ys : List ℕ) :
    words (flags l r xs ys) = (Marks.starts l xs:ℤ)::Marks.report l r xs ys := by
  simp [flags,words,Marks.report,Marks.Bits.words,List.map_flatMap]

def discover := append (single (length 140)) (append (pairs 140) (pairs 141))
def discoverSize := E.lit 1 + E.lit 2 * length 141
def find := staged Embed.find 142 discover discoverSize
def findCost (W x y : ℕ) := stagedCost discover (1+2*x+2*y) (Marks.amount W x y+1)

theorem discover_spec (h : Input B W n X l r m)
    (hx : Vector m 140 xs) (hy : Vector m 141 ys) (hl : Labels n xs) (hl' : Labels n ys)
    (hs : 1+2*xs.length+2*ys.length ≤ W) (I : Words) :
    Describes B I m discover (xs.length::(Marks.pairs l r xs ++ Marks.pairs l r ys)) := by
  have hh : xs.length ≤ B := by have := h.space;omega
  have h₁ := single_spec (I:=I) (m:=m) (fun _ ht => (ht.vector hx).length) hh
  exact h₁.append ((pairs_spec h hx hl I).append (pairs_spec h hy hl' I))

theorem find_spec (h : Input B W n X l r m)
    (hx : Vector m 140 xs) (hy : Vector m 141 ys) (hl : Labels n xs) (hl' : Labels n ys)
    (hn : 0 < xs.length) (hs : 1+2*xs.length+2*ys.length ≤ W) (I : Words) :
    Produces B I find m (findCost W xs.length ys.length) (changes 142)
      (fun t => Vector t 142 (flags l r xs ys)) := by
  let tape := xs.length::(Marks.pairs l r xs ++ Marks.pairs l r ys)
  have he : tape.length = 1+2*xs.length+2*ys.length := by
    simp [tape,Marks.pairs_length]
    omega
  have hu : (flags l r xs ys).length ≤ Marks.amount W xs.length ys.length+1 := by
    rw [flags_length]
    have hw := Strips.two W
    have hh := Nat.mul_le_mul_left (ys.length+1) (show 2 ≤ Marks.rowCost W xs.length by
      unfold Marks.rowCost;omega)
    unfold Marks.amount
    omega
  unfold findCost
  rw [← he]
  refine staged_spec (discover_spec h hx hy hl hl' hs I) ?_ hu ?_
  · intro t ht
    rw [flags_length]
    exact (lit 1).add ((lit 2).mul (ht.vector hy (by decide)).length)
  · intro t ht hm
    rw [flags_eq]
    exact Embed.find_spec _ ht (by omega) h.space (h.short hl) (h.short hl') hn hs

end DSA.RAM.UnitHeap
