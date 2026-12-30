/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ExactRAMTerm

@[expose] public section

namespace DSA.RAM.Exact

/-! The first sixteen cells contain the persistent parameters
and the loop variables. Pairwise disjoint stripes hold active
IDs, heights, predecessor words and the final address array. -/

variable {m t u : Mem} {n i j k l B r q : ℕ} {R : Rows} {I : Words}

def slot (R : Rows) (r j : ℕ) := (r*R.K+j)*4+16
def cell (R : Rows) (r q : ℕ) := (r*states R.K+q)*4+18
def bottom (i : ℕ) := i*4+19

theorem slot_lt {s : ℕ} (h : r < s) (hj : j < R.K) :
    slot R r j < slot R s k := by
  have hh := Nat.mul_le_mul_right R.K (show r+1 ≤ s from h)
  rw [add_mul,one_mul] at hh
  unfold slot
  omega

theorem cell_lt {s : ℕ} (h : r < s) (hq : q < states R.K) :
    cell R r q < cell R s k := by
  have hh := Nat.mul_le_mul_right (states R.K) (show r+1 ≤ s from h)
  rw [add_mul,one_mul] at hh
  unfold cell
  omega

def budget (R : Rows) (n : ℕ) := R.K + R.N + n + states R.K + 1

structure Enough (B : ℕ) (R : Rows) (n : ℕ) : Prop where
  jobs : n ≤ B
  count : R.K ≤ B
  rows : R.N ≤ B
  room : states R.K ≤ B
  one : 1 ≤ B

theorem enough (R : Rows) (n : ℕ) : Enough (budget R n) R n := by
  unfold budget
  constructor <;> omega

theorem Enough.power (h : Enough B R n) (hj : j ≤ R.K+1) : place R.K j ≤ B :=
  (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_right (width R.K) hj)).trans h.room

theorem Enough.base (h : Enough B R n) : radix R.K ≤ B := by
  simpa [place,radix] using h.power (Nat.le_add_left 1 R.K)

theorem Enough.width (h : Enough B R n) : width R.K ≤ B :=
  (Nat.lt_two_pow_self (n := Exact.width R.K)).le.trans h.base

structure Keep (l : ℕ) (m t : Mem) : Prop where
  before : ∀ i < l, t i = m i
  after : ∀ i, 16 ≤ i → t i = m i

namespace Keep

theorem refl (m : Mem) (l : ℕ) : Keep l m m :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem write (m : Mem) (i j : ℕ) (a : l ≤ i := by decide) (b : i < 16 := by decide) :
    Keep l m (Exact.write m i j) :=
  ⟨fun _ h => write_ne (by omega) _ _,fun _ h => write_ne (by omega) _ _⟩

theorem mono (u : Keep l m t) (h : k ≤ l := by decide) : Keep k m t :=
  ⟨fun _ hi => u.before _ (hi.trans_le h),u.after⟩

theorem trans (h : Keep l m t) (g : Keep l t u) : Keep l m u :=
  ⟨fun _ hi => (g.before _ hi).trans (h.before _ hi),
    fun _ hi => (g.after _ hi).trans (h.after _ hi)⟩

theorem update (h : Keep l m t) (i j : ℕ) (a : l ≤ i := by decide) (b : i < 16 := by decide) :
    Keep l m (Exact.write t i j) := h.trans (write t i j a b)

end Keep

structure Config (R : Rows) (n : ℕ) (m : Mem) : Prop where
  count : m 0 = R.K
  rows : m 1 = R.N
  jobs : m 2 = n
  width : m 3 = width R.K
  states : m 4 = states R.K
  place : m 5 = place R.K R.K
  radix : m 6 = radix R.K

def Listed (R : Rows) (m : Mem) (r : ℕ) :=
  ∀ s ≤ r, ∀ j < R.K, m (slot R s j) = R.id s j ∧ m (slot R s j+1) = R.ht s j

structure Env (R : Rows) (n : ℕ) (m : Mem) : Prop extends Config R n m where
  stream : Listed R m R.N

theorem Config.copy (h : Config R n m) (g : ∀ i < 7, t i = m i) : Config R n t :=
  ⟨(g _ (by decide)).trans h.count,(g _ (by decide)).trans h.rows,(g _ (by decide)).trans h.jobs,
    (g _ (by decide)).trans h.width,(g _ (by decide)).trans h.states,
    (g _ (by decide)).trans h.place,(g _ (by decide)).trans h.radix⟩

theorem Listed.stable (h : Listed R m r) (g : Keep l m t) : Listed R t r := by
  intro s hs j hj
  rw [g.after _ (by unfold slot; omega),g.after _ (by unfold slot; omega)]
  exact h _ hs _ hj

theorem Env.stable (h : Env R n m) (g : Keep l m t) (hl : 7 ≤ l := by decide) : Env R n t :=
  ⟨h.toConfig.copy (g.mono hl).before,h.stream.stable g⟩

namespace Term

def spot (r j : E) := (r * reg 0 + j)*E.lit 4 + E.lit 16
def index (r q : E) := (r * reg 4 + q)*E.lit 4 + E.lit 18
def adr (i : E) := i*E.lit 4 + E.lit 19
def digitAt (q j : E) := q / power (j * reg 3) % reg 6
def topAt (q : E) := q / reg 5
def tag (r j : E) := E.get (spot r j)
def ht (r j : E) := E.get (spot r j + E.lit 1)

variable {a b : E}

theorem slot_term (h : Term B I m a r) (g : Term B I m b j) (c : Config R n m) :
    Term B I m (spot a b) (slot R r j) :=
  ((((h.mul (register c.count)).add g).mul (lit 4)).add (lit 16))

theorem index_term (h : Term B I m a r) (g : Term B I m b q) (c : Config R n m) :
    Term B I m (index a b) (cell R r q) :=
  ((((h.mul (register c.states)).add g).mul (lit 4)).add (lit 18))

theorem bottom_term (h : Term B I m a i) : Term B I m (adr a) (bottom i) :=
  (h.mul (lit 4)).add (lit 19)

theorem digit_term (h : Term B I m a q) (g : Term B I m b j)
    (c : Config R n m) (e : Enough B R n) (hj : j < R.K) :
    Term B I m (digitAt a b) (digit R.K q j) :=
  (h.div ((g.mul (register c.width)).pow (e.power (by omega))) (place_pos _ _)).mod
    (register c.radix) (rad_pos _)

theorem cap_term (h : Term B I m a q) (c : Config R n m) :
    Term B I m (topAt a) (cap R.K q) := h.div (register c.place) (place_pos _ _)

theorem id_term (h : Term B I m a r) (g : Term B I m b j) (c : Env R n m)
    (hr : r ≤ R.N) (hj : j < R.K) : Term B I m (tag a b) (R.id r j) :=
  (h.slot_term g c.toConfig).get (c.stream _ hr _ hj).1

theorem ht_term (h : Term B I m a r) (g : Term B I m b j) (c : Env R n m)
    (hr : r ≤ R.N) (hj : j < R.K) : Term B I m (ht a b) (R.ht r j) :=
  ((h.slot_term g c.toConfig).add (lit 1)).get (c.stream _ hr _ hj).2

end Term

end DSA.RAM.Exact
