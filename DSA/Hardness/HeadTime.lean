/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.HeadStart
public import DSA.Integer
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

/-!
# The timed initial prefix

At time 5i the i-th merge has yet to take place. Five new slots
are used per merge. The second outer child of each division becomes
the departing head at the next merge. The final head survives.
-/

namespace DSA.Hardness
open Finset Spacing
open Spacing.Division (Kind live size offset)
open Spacing.Division.Kind

deriving instance Fintype for Spacing.Division.Kind

namespace Head.Timed

abbrev Id (h : ℕ) := Unit ⊕ (Fin h ⊕ Fin h × Kind)

variable {a h : ℕ}

def root : Id h := .inl ()
def due (i : Fin h) : Id h := .inr (.inl i)
def job (i : Fin h) (k : Kind) : Id h := .inr (.inr (i,k))

def current (i : Fin h) : Id h :=
  if hi : 0 < i.val then job ⟨i.val-1, by omega⟩ second else root

def birth : Kind → ℕ
  | parent => 1
  | ten | eleven => 2
  | first | three => 3
  | second | four => 4
  | last => 5

def death (i : Fin h) : Kind → ℕ
  | parent => 5*i.val+2
  | ten => 5*i.val+3
  | eleven => 5*i.val+4
  | three | four => 5*i.val+5
  | second => 5*i.val+6
  | first | last => 5*h+1

def start : Id h → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (i,k)) => 5*i.val + birth k

def stop : Id h → ℕ
  | .inl _ => 1
  | .inr (.inl i) => 5*i.val+1
  | .inr (.inr (i,k)) => death i k

def units : Id h → ℕ
  | .inl _ => 7
  | .inr (.inl _) => 14
  | .inr (.inr (_,k)) => size k

def tag : Id h → Job
  | .inl _ => .head
  | .inr (.inl _) => .waiting
  | .inr (.inr (_,second)) => .head
  | .inr (.inr (_,last)) => .blue
  | _ => .red

def home : Id h → ℕ
  | .inl _ => 0
  | .inr (.inl i) => 14*i.val+7
  | .inr (.inr (i,k)) => 14*i.val + offset k

def height (a : ℕ) (j : Id h) := units j * a

def peak (h a : ℕ) := (2*h+1)*(7*a)

def Active (j : Id h) (t : ℕ) : Prop := start j ≤ t ∧ t < stop j

instance (j : Id h) (t : ℕ) : Decidable (Active j t) := by unfold Active; infer_instance

def atTime (h t : ℕ) : Finset (Id h) := univ.filter (fun j => Active j t)

@[simp] theorem mem_atTime {j : Id h} {t : ℕ} : j ∈ atTime h t ↔ Active j t := by
  simp [atTime]

def fixed (i : Fin h) : Finset (Id h) :=
  ((Iio i).image (fun j => job j first) ∪ (Iio i).image (fun j => job j last)) ∪
    (Ioi i).image due

theorem times (j : Id h) : start j < stop j ∧ stop j ≤ 5*h+1 := by
  rcases j with ⟨⟩ | i | ⟨i,k⟩
  · simp [start,stop]
  · simp only [start,stop]; omega
  · cases k <;> simp only [start,stop,birth,death] <;> omega

theorem sizes (j : Id h) : 0 < units j ∧ units j ≤ 21 := by
  rcases j with ⟨⟩ | i | ⟨i,k⟩
  · simp [units]
  · simp [units]
  · cases k <;> simp [units,size]

def input (h : ℕ) (ha : 0 < a) : Instance (Id h) where
  start j := start j
  stop j := stop j
  height j := height a j
  valid j := by exact_mod_cast (times j).1
  pos j := by exact_mod_cast Nat.mul_pos (sizes j).1 ha

theorem integral (h : ℕ) (ha : 0 < a) : (input h ha).Integral (height a) := fun _ => rfl

theorem active (ha : 0 < a) (j : Id h) (t : ℕ) :
    (input h ha).Active j t ↔ Active j t := by
  simp [Instance.Active, input, Active]

theorem live_eq (h : ℕ) (ha : 0 < a) (t : ℕ) :
    (input h ha).live t = atTime h t := by
  ext j
  rw [Instance.mem_live, active, mem_atTime]

theorem current_size (i : Fin h) : units (current i) = 7 ∧ tag (current i) = .head := by
  unfold current
  split <;> exact ⟨rfl,rfl⟩

theorem count (h : ℕ) : Fintype.card (Id h) = 1+9*h := by
  have hk : Fintype.card Kind = 8 := by decide
  simp only [Id,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,hk]
  omega

end Head.Timed
end DSA.Hardness
