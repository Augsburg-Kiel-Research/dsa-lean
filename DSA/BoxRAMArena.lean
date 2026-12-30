/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMFive
public import DSA.VectorSort

@[expose] public section

/-!
# Immutable vectors for the unit-boxing controller

Registers 128–255 in the natural-number array language hold
scalars or addresses of immutable vectors. The first cell of a
vector stores its length. Memory from register 0's value to the
boundary in register 12 is free for fresh allocations. Registers
below 128 serve as temporary cells during scans and calls.
-/
namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}

def Slot (d : ℕ) := 128 ≤ d ∧ d < 256
instance (d : ℕ) : Decidable (Slot d) := by unfold Slot;infer_instance

theorem Slot.fit (h : Slot d) : Fit (.lit d) := by
  have hh := short (B:=256) h.2.le
  rw [show span 256 = 11 from rfl] at hh
  simp only [Fit,E.depth,E.bill,E.weight,limit]
  omega

structure Space (B : ℕ) (m : Mem) (n : ℕ) : Prop where
  start : 256 ≤ m 0
  boundary : m 12 = B
  room : m 0+n ≤ B
  free : ∀ i, B ≤ i → m i = 0

structure Slice (m : Mem) (a : ℕ) (xs : List ℕ) : Prop where
  lo : 256 ≤ a
  hi : a+1+xs.length ≤ m 0
  size : m a = xs.length
  data : ∀ i (hi : i < xs.length), m (a+1+i) = xs[i]

structure Vector (m : Mem) (d : ℕ) (xs : List ℕ) : Prop where
  slot : Slot d
  view : Slice m (m d) xs

structure Keep (m t : Mem) : Prop where
  le : m 0 ≤ t 0
  same : ∀ i, 256 ≤ i → i < m 0 → t i = m i

structure ReadOnly (m t : Mem) : Prop extends Keep m t where
  vars : ∀ i, Slot i → t i = m i

structure Grew (S : ℕ → Prop) (m t : Mem) (n : ℕ) : Prop extends Keep m t where
  vars : ∀ i, Slot i → ¬ S i → t i = m i
  hi : t 0 ≤ m 0+n
  boundary : t 12 = m 12
  free : ∀ i, m 12 ≤ i → t i = m i

def Produces (B : ℕ) (I : Words) (c : Cmd) (m : Mem) (n : ℕ)
    (S : ℕ → Prop) (P : Mem → Prop) :=
  Space B m n → ∃ t, Runs B I c m t n ∧ Grew S m t n ∧ P t

def dest (d : ℕ) := fun j => j = d

theorem Space.weaken (h : Space B m n) (hk : k ≤ n) : Space B m k :=
  ⟨h.start,h.boundary,by have := h.room;omega,h.free⟩

theorem Space.next (h : Space B m (n+k)) (hg : Grew S m t n) : Space B t k := by
  refine ⟨h.start.trans hg.le,hg.boundary.trans h.boundary,?_,?_⟩
  · have := h.room
    have := hg.hi
    omega
  · intro j hj
    rw [hg.free j (by rw [h.boundary];exact hj),h.free _ hj]

theorem Grew.trans (h : Grew S m t n) (h' : Grew T t u k) :
    Grew (fun i => S i ∨ T i) m u (n+k) := by
  refine ⟨⟨h.le.trans h'.le,?_⟩,?_,?_,h'.boundary.trans h.boundary,?_⟩
  · intro i hi hj
    exact (h'.same i hi (hj.trans_le h.le)).trans (h.same _ hi hj)
  · intro i hi hj
    exact (h'.vars i hi (fun hh => hj (.inr hh))).trans
      (h.vars i hi (fun hh => hj (.inl hh)))
  · have := h.hi
    have := h'.hi
    omega
  · intro i hi
    rw [h'.free i (by rw [h.boundary];exact hi),h.free _ hi]

theorem Grew.weaken (h : Grew S m t n) (hk : n ≤ k) (hst : ∀ i, S i → T i) :
    Grew T m t k :=
  ⟨h.toKeep,fun i hi hj => h.vars i hi (fun he => hj (hst _ he)),
    h.hi.trans (Nat.add_le_add_left hk _),h.boundary,h.free⟩

theorem Produces.seq (h : Produces B I c m n S P)
    (h' : ∀ t, Grew S m t n → P t → Produces B I g t k T Q) :
    Produces B I (c ▷ g) m (n+k) (fun i => S i ∨ T i) Q := by
  intro hs
  obtain ⟨t,he,ht,hp⟩ := h (hs.weaken (by omega))
  obtain ⟨u,hf,hu,hq⟩ := h' _ ht hp (hs.next ht)
  exact ⟨u,he.seq hf,ht.trans hu,hq⟩

theorem Produces.weaken (h : Produces B I c m n S P) (hk : n ≤ k)
    (hst : ∀ i, S i → T i) (hp : ∀ t, Grew S m t n → P t → Q t) :
    Produces B I c m k T Q := by
  intro hs
  obtain ⟨t,he,ht,hq⟩ := h (hs.weaken hk)
  exact ⟨t,he.weaken hk,ht.weaken hk hst,hp t ht hq⟩

theorem Keep.slice (h : Keep m t) (hx : Slice m a xs) : Slice t a xs := by
  have := hx.lo
  have := hx.hi
  exact ⟨hx.lo,hx.hi.trans h.le,(h.same _ hx.lo (by omega)).trans hx.size,
    fun i hi => (h.same _ (by omega) (by omega)).trans (hx.data _ hi)⟩

theorem Grew.vector (h : Grew S m t n) (hx : Vector m d xs) (hd : ¬ S d) : Vector t d xs := by
  refine ⟨hx.slot,?_⟩
  rw [h.vars d hx.slot hd]
  exact h.toKeep.slice hx.view

theorem ReadOnly.vector (h : ReadOnly m t) (hx : Vector m d xs) : Vector t d xs := by
  refine ⟨hx.slot,?_⟩
  rw [h.vars d hx.slot]
  exact h.toKeep.slice hx.view

theorem ReadOnly.refl (m : Mem) : ReadOnly m m :=
  ⟨⟨le_rfl,fun _ _ _ => rfl⟩,fun _ _ => rfl⟩

def length (d : ℕ) : E := .get (reg d)
def entry (d : ℕ) (e : E) : E := .get (reg d + E.lit 1 + e)

theorem Vector.length (h : Vector m d xs) : Term B I m (UnitHeap.length d) xs.length :=
  (register (rfl : m d = m d)).get h.view.size

theorem Vector.entry (h : Vector m d xs) (he : Term B I m e i) (hi : i < xs.length) :
    Term B I m (UnitHeap.entry d e) xs[i] :=
  (((register (rfl : m d = m d)).add (lit 1)).add he).get (h.view.data _ hi)

theorem scalar (he : Term B I m e x) (hx : x ≤ B)
    (hd : Slot d := by decide) (hf : Fit e := by decide) :
    Produces B I (set (.lit d) e) m 1 (dest d) (fun t => t d = x) := by
  intro hs
  have h₁ := hd.1
  have h₂ := hd.2
  have h₃ := hs.start
  have h₄ := hs.room
  have h₅ := hs.boundary
  refine ⟨_,he.assign _ hx hf hd.fit,⟨⟨?_,?_⟩,?_,?_,?_,?_⟩,write_eq ..⟩
  · rw [write_ne (by omega)]
  · exact fun _ hi _ => write_ne (by omega) _ _
  · exact fun _ _ h => write_ne h _ _
  · rw [write_ne (by omega)];omega
  · exact write_ne (by omega) _ _
  · exact fun _ hi => write_ne (by omega) _ _

end DSA.RAM.UnitHeap
