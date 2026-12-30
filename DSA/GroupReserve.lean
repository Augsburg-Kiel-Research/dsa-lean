/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupStash
public import DSA.BoxRAMInterface

@[expose] public section

namespace DSA.RAM.Grouping.Bridge
open Exact Exact.Term AuxCatalogue
open scoped DSA.RAM.Block

variable {B a b k l d i j y x q w : ℕ} {m n t v : Mem} {I : Words}
    {ι : Type} {D : AuxCatalogue.Data ι B} {p : D.Group} {xs : List ι}

open UnitHeap.Multi
variable {c : Cmd}

set_option exponentiation.threshold 10000

def base (D : AuxCatalogue.Data ι B) (q : ℕ) := D.a+D.s+D.n+q+D.h+2
def width (D : AuxCatalogue.Data ι B) (q : ℕ) := (base D q)^1024

structure Room (D : AuxCatalogue.Data ι B) (q : ℕ) : Prop where
  address : 256 ≤ D.a
  large : width D q ^ 8 ≤ B

theorem Room.base_le (r : Room D q) : 258 ≤ base D q := by
  have := r.address
  unfold base
  omega

theorem Room.pad (_r : Room D q) : base D q ≤ width D q :=
  Nat.le_self_pow (by decide : 1024 ≠ 0) _

theorem Room.word (r : Room D q) : width D q ≤ B :=
  (Nat.le_self_pow (by decide : 8 ≠ 0) _).trans r.large

theorem size_linear (v : ℕ) : (v^1024).size ≤ 1024*v+1 := by
  have hh := Nat.size_le_size (Nat.pow_le_pow_left (Nat.lt_size_self v).le 1024)
  rw [← pow_mul,Nat.size_pow] at hh
  have hu : v.size ≤ v := Nat.size_le_self _
  omega

theorem triple (hv : 258 ≤ x) : 1025*x+3 ≤ x^3 := by
  have hs : 1026 ≤ x^2 := (by decide : 1026 ≤ 258^2).trans (Nat.pow_le_pow_left hv 2)
  rw [pow_succ]
  have := Nat.mul_le_mul_right x hs
  omega

theorem Room.factor (r : Room D q) :
    rate q (width D q) ≤ (base D q)^768 := by
  have hh := size_linear (base D q)
  have he : q ≤ base D q := by unfold base;omega
  have hu : q + (width D q).size + 2 ≤ base D q ^ 3 := by
    unfold width
    have := triple r.base_le
    omega
  unfold rate
  rw [show 768 = 3*256 by decide,pow_mul]
  exact Nat.pow_le_pow_left hu _

theorem Room.extra (r : Room D q) (hk : k ≤ D.n) :
    startTop D.a k + rate q (width D q)*k + 3*k ≤ B := by
  let v := base D q
  have hv : 258 ≤ v := r.base_le
  have hx : D.a + k ≤ v := by unfold v base;omega
  have ht : startTop D.a k ≤ 5*v := by unfold startTop atVector;omega
  have hp : rate q (width D q)*k ≤ v^769 := by
    rw [pow_succ]
    exact Nat.mul_le_mul r.factor (by omega)
  have hz : v ≤ v^769 := Nat.le_self_pow (by decide : 769 ≠ 0) _
  apply le_trans _ r.large
  unfold width at hp ⊢
  rw [← pow_mul]
  apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < v) (by decide : 770 ≤ 1024*8))
  rw [pow_succ v 769]
  have := Nat.mul_le_mul_left (v^769) (by omega : 9 ≤ v)
  omega

theorem Room.allocate (r : Room D q) (hk : k ≤ D.n) :
    startTop D.a k + rate q (width D q)*k ≤ B :=
  (Nat.le_add_right ..).trans (r.extra hk)

theorem Room.width_low (r : Room D q) (hk : k ≤ D.n) :
    (D.s+k+q+D.h+2)^256 ≤ width D q := by
  exact (Nat.pow_le_pow_left (by unfold base;omega : D.s+k+q+D.h+2 ≤ base D q) 256).trans
    (Nat.pow_le_pow_right (show 0 < base D q by have := r.base_le;omega) (by decide))

end DSA.RAM.Grouping.Bridge
