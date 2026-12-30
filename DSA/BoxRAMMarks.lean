/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMRecovery

@[expose] public section

/-!
# Median and inherited rows on ranked endpoints

A nonempty node lists its jobs in start order, followed by the
inherited intervals. For each inherited interval the machine will
emit a touching bit and a variation bit. Their conjunction selects
exactly the intervals whose endpoints are needed as marks.
-/
namespace DSA.RAM.Marks
open Block
open Strips (width narrow two)
open Recover (Store Cmd Reg Base get got get_spec)
open scoped DSA.RAM.Block
variable {n a e j W u k : ℕ} {l r : ℕ → ℕ} {X : Instance ℕ}
    {xs ys zs : List ℕ} {I : Input} {s t : Store}

def pairs (l r : ℕ → ℕ) (xs : List ℕ) := xs.flatMap fun i => [l i,r i]
def tape (l r : ℕ → ℕ) (xs ys : List ℕ) : Input :=
  ((xs.length:ℤ)::(pairs l r xs ++ pairs l r ys).map Int.ofNat).toArray

def short (l r : ℕ → ℕ) (W : ℕ) (xs : List ℕ) := ∀ j ∈ xs, l j ≤ W ∧ r j ≤ W

structure Bits where
  used : Bool
  varies : Bool

def zero : Bits := ⟨false,false⟩

def Bits.join (x y : Bits) : Bits := ⟨x.used || y.used,x.varies || y.varies⟩
def Bits.words (x : Bits) : List ℤ := [x.used.toNat,x.varies.toNat]

def sample (l r : ℕ → ℕ) (e j : ℕ) : Bits :=
  ⟨decide (l e < r j) && decide (l j < r e), decide (l j < l e) || decide (r e < r j)⟩

def status (l r : ℕ → ℕ) (e : ℕ) (xs : List ℕ) : Bits :=
  ⟨xs.any (fun j => (sample l r e j).used),xs.any (fun j => (sample l r e j).varies)⟩

theorem join_assoc (x y z : Bits) : (x.join y).join z = x.join (y.join z) := by
  simp [Bits.join,Bool.or_assoc]

theorem join_cons (l r : ℕ → ℕ) (e j : ℕ) (xs : List ℕ) :
    status l r e (j::xs) = (sample l r e j).join (status l r e xs) := by
  simp [status,Bits.join]

def report (l r : ℕ → ℕ) (xs ys : List ℕ) := ys.flatMap fun e => (status l r e xs).words

theorem pairs_cons (l r : ℕ → ℕ) (j : ℕ) (xs : List ℕ) :
    pairs l r (j::xs) = l j :: r j :: pairs l r xs := rfl

theorem pairs_length (l r : ℕ → ℕ) (xs : List ℕ) : (pairs l r xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons j xs ih => simp [pairs_cons,ih,Nat.mul_succ]

theorem pairs_start (l r : ℕ → ℕ) (hi : j < xs.length) :
    (pairs l r xs)[2*j]'(by rw [pairs_length];omega) = l xs[j] := by
  induction xs generalizing j with
  | nil => simp at hi
  | cons i xs ih =>
    cases j with
    | zero => rfl
    | succ j =>
      have hh : j < xs.length := by simpa using hi
      simpa only [pairs_cons,Nat.mul_succ,List.getElem_cons_succ] using ih hh

theorem tape_size (l r : ℕ → ℕ) (xs ys : List ℕ) :
    (tape l r xs ys).size = 1+2*xs.length+2*ys.length := by
  simp [tape,pairs_length]
  omega

theorem tape_start (l r : ℕ → ℕ) (ys : List ℕ) (hi : j < xs.length) :
    (tape l r xs ys)[1+2*j]'(by rw [tape_size];omega) = (l xs[j]:ℤ) := by
  simp only [tape,List.getElem_toArray,add_comm 1,List.getElem_cons_succ,List.getElem_map]
  rw [List.getElem_append_left (by rw [pairs_length];omega),pairs_start l r hi]
  rfl

theorem used_iff (h : Recover.Ranked X l r) (he : e ∈ ys) :
    (status l r e xs).used = true ↔ e ∈ Box.Algorithm.used X ys.toFinset xs := by
  simp [status,sample,Box.Algorithm.used,he,Instance.Meet,h.start,h.stop]

theorem varying_iff (h : Recover.Ranked X l r) (he : e ∈ ys) :
    ((status l r e xs).used && (status l r e xs).varies) = true ↔
      e ∈ Box.Algorithm.varying X ys.toFinset xs := by
  simp only [Bool.and_eq_true,used_iff h he,Box.Algorithm.varying,Finset.mem_filter]
  simp [status,sample,h.start,h.stop]

def starts (l : ℕ → ℕ) (xs : List ℕ) :=
  if h : xs.length/2 < xs.length then l xs[xs.length/2] else 0

def selected (l r : ℕ → ℕ) (xs ys : List ℕ) :=
  ys.filter fun i => (status l r i xs).used && (status l r i xs).varies

theorem marks_eq (h : Recover.Ranked X l r) (xs ys : List ℕ) :
    Box.Algorithm.markers X ys.toFinset xs (Box.Fast.median X xs) =
      let v := (selected l r xs ys).toFinset
      (insert (starts l xs:ℚ) ((v.image fun i => (l i:ℚ)) ∪ (v.image fun i => (r i:ℚ)))).sort := by
  have he : (selected l r xs ys).toFinset = Box.Algorithm.varying X ys.toFinset xs := by
    ext i
    rw [List.mem_toFinset,selected,List.mem_filter]
    constructor
    · exact fun hh => (varying_iff h hh.1).mp hh.2
    · intro hi
      have hi' := List.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
      exact ⟨hi',(varying_iff h hi').mpr hi⟩
  have hm : Box.Fast.median X xs = (starts l xs:ℚ) := by
    unfold Box.Fast.median starts
    split <;> simp [h.start]
  dsimp only
  rw [he,hm,Box.Algorithm.markers]
  simp only [funext h.start,funext h.stop]

end DSA.RAM.Marks
