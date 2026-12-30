/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinUpperProgram

@[expose] public section

/-!
# Replicating the rounded objects on binary tapes

An empty override table constructs the lower instance. Supplying
a reduced exponent for an object instead constructs an intermediate
state. The program bounds replication by the unary budget, even on
inconsistent input tapes.
-/
namespace DSA.Join.BatchPair.SplitCode
open Batch Machine

abbrev Caps := List (Code.Key × ℕ)
abbrev Request := Code.Source × Caps

def threshold (v : Code.Numbers) := 2*(1/(v.2.2:ℚ))/v.1
def lambda (v : Code.Numbers) := Code.cutoff v/2
def exponent (v : Code.Numbers) (h : ℚ) := Nat.clog 2 ⌈h/lambda v⌉₊
def grid (v : Code.Numbers) := Code.unit v / 2^exponent v (2*threshold v)
def rounded (v : Code.Numbers) (r : Row) := Code.unit v * ⌈r.2.2/Code.unit v⌉₊

def copies (v : Code.Numbers) (c : Caps) (b : Code.Object) : ℕ :=
  let n := if b.2.2.2 ≤ threshold v then exponent v (rounded v b.2) else 0
  2 ^ ((c.lookup b.1).getD n)

def duplicate (v : Code.Numbers) (c : Caps) (pad : ℕ) (b : Code.Object) :=
  let n := copies v c b
  let k := (List.range (pad+1)).idxOf n
  List.replicate k (b.2.1,b.2.2.1,rounded v b.2/n)

def table (s : Request) (pad : ℕ) : List Row :=
  (Code.objects s.1).flatMap (duplicate s.1.1 s.2 pad)

def bound (v : Code.Numbers) := peakBound v.2.1 v.2.2 ⌈1/v.1⌉₊

def solve (s : Request) (pad : ℕ) :=
  let rs := table s pad
  let g := grid s.1.1
  let w := Code.sweep g rs pad
  (Code.height g w,(List.range rs.length).map (Code.read g w))

theorem capped {n pad : ℕ} (h : n ≤ pad) : (List.range (pad+1)).idxOf n = n := by
  let i : Fin (List.range (pad+1)).length := ⟨n,by simp; omega⟩
  have hh := List.get_idxOf List.nodup_range i
  simpa [i,List.get_eq_getElem] using hh

theorem clog (n : ℕ) : Nat.clog 2 n = if n ≤ 1 then 0 else (n-1).log2+1 := by
  split
  · exact Nat.clog_of_right_le_one (by assumption) _
  · rename_i h
    have hu : n-1 ≠ 0 := by omega
    apply le_antisymm
    · apply Nat.clog_le_of_le_pow
      have hh := Nat.lt_log2_self (n := n-1)
      omega
    · rw [Nat.succ_le_iff,Nat.lt_clog_iff_pow_lt (by decide)]
      have hh := Nat.log2_self_le hu
      omega

variable {n : ℕ} {Y : Instance (Fin n)} {p : Params} {r : Fin n → Fin p.Q}
    (hr : Compatible Y p r)

def sequence (e : Fin p.Q → ℕ) :=
  (Code.ids hr).flatMap fun i =>
    (List.finRange (2^e (tag (Code.queues hr) i))).map
      (Sigma.mk (β := fun j => Fin (2^e (tag (Code.queues hr) j))) i)

theorem no_dups (e : Fin p.Q → ℕ) : (sequence hr e).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro j _
    apply List.Nodup.map _ (List.nodup_finRange _)
    intro i k he
    simpa using he
  · apply (Code.ids_nodup hr).imp
    intro i j h
    apply List.disjoint_left.mpr
    intro a hi hj
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨v,_,he⟩ := List.mem_map.mp hj
    exact h (congrArg Sigma.fst he.symm)

theorem complete (e : Fin p.Q → ℕ) (i) : i ∈ sequence hr e := by
  rcases i with ⟨i,k⟩
  exact List.mem_flatMap.mpr ⟨i,(Code.queues hr).complete (fun _ => List.mem_finRange _) i,
    List.mem_map.mpr ⟨k,List.mem_finRange _,rfl⟩⟩

def perm (e : Fin p.Q → ℕ) :
    Fin (sequence hr e).length ≃ Copies.Copy (tag (Code.queues hr)) e where
  toFun := (sequence hr e).get
  invFun i := ⟨_,List.idxOf_lt_length_iff.mpr (complete hr e i)⟩
  left_inv i := Fin.ext (List.get_idxOf (no_dups hr e) i)
  right_inv _ := List.idxOf_get _

def options (e : Fin p.Q → ℕ) : Caps :=
  (Code.ids hr).map fun i => (Code.key hr i,e (tag (Code.queues hr) i))

theorem entry (e : Fin p.Q → ℕ) (i : Code.Group hr) :
    (options hr e).lookup (Code.key hr i) = some (e (tag (Code.queues hr) i)) := by
  have hi : i ∈ Code.ids hr := (Code.queues hr).complete (fun _ => List.mem_finRange _) _
  unfold options
  generalize Code.ids hr = l at hi ⊢
  induction l with
  | nil => contradiction
  | cons j l ih =>
    by_cases hj : i = j
    · simp [hj]
    · have h₁ := (Code.key_inj hr).ne hj
      simpa [List.lookup,beq_eq_false_iff_ne.mpr h₁,beq_eq_false_iff_ne.mpr h₁.symm] using
        ih ((List.mem_cons.mp hi).resolve_left hj)

end DSA.Join.BatchPair.SplitCode
