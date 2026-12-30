/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.VectorSortOrder

@[expose] public section

/-!
# Vector sorting workspace

Addresses 96, 97, 98 contain the start a, length n and maximum
key U. The read-only vector occupies [a,a+n). The result and
work array occupy [a+n,a+2n) and [a+2n,a+3n), respectively.
Only 99, 100, 101 are scratch registers in memory.
-/

namespace DSA.RAM.Exact.VectorSort
open Block Term
open scoped DSA.RAM.Block

structure Params (B : ℕ) where
  a : ℕ
  n : ℕ
  U : ℕ
  key : ℕ → ℕ
  room : 102 ≤ a
  size : n ≤ B
  cap : U ≤ B
  keys : ∀ i < n, key i ≤ U

variable {B : ℕ} {D : Params B} {m s t : Mem} {p i j a b x y : ℕ}
    {xs : List ℕ} {I : Words}

def Arr (m : Mem) (a : ℕ) (xs : List ℕ) :=
  ∀ i (hi : i < xs.length), m (a+i) = xs[i]

theorem Arr.write (h : Arr m a xs) (i y : ℕ) (hi : i < a ∨ a+xs.length ≤ i) :
    Arr (Exact.write m i y) a xs := by
  intro j hj
  rw [write_ne (by omega),h j hj]

theorem Arr.push (h : Arr m a xs) (x : ℕ) :
    Arr (Exact.write m (a+xs.length) x) a (xs++[x]) := by
  intro i hi
  by_cases hh : i < xs.length
  · rw [write_ne (by omega),List.getElem_append_left hh,h i hh]
  · have he : i = xs.length := by simp at hi; omega
    subst i
    rw [write_eq,List.getElem_append_right le_rfl]
    simp

def Protected (D : Params B) (s m : Mem) :=
  ∀ j, (j < 99 ∨ 102 ≤ j) → (j < D.a+D.n ∨ D.a+3*D.n ≤ j) → m j = s j

structure Base (D : Params B) (s m : Mem) : Prop where
  addr : m 96 = D.a
  count : m 97 = D.n
  upper : m 98 = D.U
  source : ∀ i < D.n, m (D.a+i) = D.key i
  safe : Protected D s m

theorem Base.write (h : Base D s m) {i : ℕ} (x : ℕ)
    (hi : (99 ≤ i ∧ i < 102) ∨ (D.a+D.n ≤ i ∧ i < D.a+3*D.n)) :
    Base D s (Exact.write m i x) := by
  have := D.room
  refine ⟨(write_ne (by omega) _ _).trans h.addr,(write_ne (by omega) _ _).trans h.count,
    (write_ne (by omega) _ _).trans h.upper,?_,?_⟩
  · intro j hj
    rw [write_ne (by omega),h.source _ hj]
  · intro j hj hk
    rw [write_ne (by omega),h.safe _ hj hk]

def result := reg 96 + reg 97
def extra := result + reg 97
def atResult := result + reg 100
def atExtra := extra + reg 100
def output := extra + reg 101
def selected := E.get atResult
def value := E.get (reg 96 + selected)
def current := value / power (reg 99) % E.lit 2

theorem Base.result (h : Base D s m) : Term B I m result (D.a + D.n) :=
  (register h.addr).add (register h.count)

theorem Base.extra (h : Base D s m) : Term B I m extra (D.a+D.n+D.n) :=
  h.result.add (register h.count)

theorem Base.out (h : Base D s m) (hc : m 101 = x) :
    Term B I m output (D.a+D.n+D.n+x) := h.extra.add (register hc)

theorem Base.index (h : Base D s m) (hj : m 100 = j) (ha : Arr m (D.a+D.n) xs)
    (hi : j < xs.length) : Term B I m selected xs[j] :=
  (h.result.add (register hj)).get (ha _ hi)

theorem Base.current (h : Base D s m) (hs : m 99 = p) (hp : p < D.U.size)
    (hj : m 100 = j) (ha : Arr m (D.a+D.n) xs) (hi : j < xs.length)
    (hn : xs[j] < D.n) : Term B I m current (bit D.key p xs[j]) := by
  have hv := ((register (B := B) (I := I) h.addr).add (h.index hj ha hi)).get (h.source _ hn)
  have he : 2^p ≤ B := (Nat.lt_size.mp hp).trans D.cap
  exact (hv.div ((register hs).pow he) (by positivity)).mod (lit 2) (by decide)

end DSA.RAM.Exact.VectorSort
