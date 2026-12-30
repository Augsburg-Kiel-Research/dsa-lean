/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.Six
public import DSA.Hardness.GridRooms
public import DSA.Hardness.GridCapacityRead
import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Counting rooms when the array has no division rounds

A single red parent of arbitrary height directly supplies the
candidate room in each chamber. We charge excess width only at
the central snapshot.
-/

namespace DSA.Hardness.Grid
open Finset Spacing

variable {ι R I : Type} [Fintype ι] [Fintype R] [Fintype I] {w D m H : ℕ}

theorem Band.plain_suffix {B : Band ι H} {hw : 0 < w} {S : Prefix I}
    {z : R ⊕ I → ℕ}
    (hp : ((plain R hw).P.splice S).Packed z H)
    (h : B.Safe ((plain R hw).P.splice S) z)
    (hm : m = Fintype.card R)
    (total : H = B.walls.card + Fintype.card R*w + D)
    (short : ∀ i, (B.c i).span < 2*w)
    (root : ∀ i, ∃ r, z (.inl r) ∈ Ico (B.c i).lo (B.c i).hi) :
    ∃ A : Finset ℕ, Capacity S (fun j => z (.inr j)) A m D w ∧
      Fintype.card ι ≤ A.card + D := by
  let P := (plain R hw).P
  have hu := plain_uniform R hw
  have hl := ((P.splice_packed_iff S hu).mp hp).1
  have safe : B.Safe P (z ∘ Sum.inl) :=
    ⟨fun i j => h.endpts i (.inl j),fun j => h.free (.inl j)⟩
  have pick (i : ι) :
      ∃ c : ((B.c i).line (P.line hw hu hl)
        (safe.last i hw hu hl)).Mark 1, Prefix.potential c = 0 := by
    apply Band.singleton _ (short i)
    obtain ⟨r,hr⟩ := root i
    refine ⟨z (.inl r)-(B.c i).lo,(B.c i).mem.mpr ?_⟩
    have hz := mem_Ico.mp hr
    rw [Nat.add_sub_of_le hz.1]
    exact ⟨by unfold Chamber.span; omega,P.mem_side.mpr ⟨⟨r,rfl⟩,rfl,rfl⟩⟩
  choose c hc using pick
  obtain ⟨A,g,bound⟩ := B.rooms_all safe hl hw hu (plain_load R hw _ le_rfl) total
    (N := 1) (m := 1) rfl c
  have eq : Fintype.card P.Last = Fintype.card R :=
    Fintype.card_congr ⟨Subtype.val, fun r => ⟨r,rfl⟩, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨A',he,hc'⟩ := Band.collect (P := P) (S := S) hp h hu hw
    (hm.trans (plain_red R hw).symm) (D := D) (by rw [eq]; exact total) A g
  exact ⟨A',hc',by simpa only [he,hc,sum_const_zero,add_zero,mul_one] using bound⟩

variable {u a q L : ℕ}

theorem simple_rooms (hu : 0 < u) (ha : 0 < a) (hm : m = 2*u^2) (S : Prefix I)
    {y : Job u (Block u ⊕ I) → ℕ}
    (hp : (tape hu ha (simple ha S)).Packed y (4*(2*u^2)*a+D)) :
    ∃ (z : I → ℕ) (A : Finset ℕ), Capacity S z A m D (2*a) ∧
      m ≤ A.card + D + (48*u+5)*(D/a)+50 := by
  obtain ⟨U,loss,ok⟩ := isolated_sharp hp
  choose l r bound using fun i : ↥U => ok i.val i.property
  obtain ⟨B,h,hw,short,hit⟩ := chamber_data hp U l r bound
  have tot : 4*(2*u^2)*a+D = B.walls.card + Fintype.card (Block u)*(2*a) + D := by
    rw [hw,block_card]
    ring
  have init (i : ↥U) : ∃ t, y (test (.inl t)) ∈ Ico (B.c i).lo (B.c i).hi := ⟨i.val,hit i⟩
  obtain ⟨A,cap,hA⟩ := Band.plain_suffix (R := Block u) (S := S) (hw := Nat.mul_pos (by decide) ha)
    (restrict hp) h (hm.trans (block_card u).symm) tot short init
  rw [Fintype.card_coe] at hA
  exact ⟨_,A,cap,by omega⟩

theorem six_loss (hu : 4 ≤ u) (rooms : m ≤ H + D + (48*u+5)*(D/12)+50) :
    53*L*(m-H)+17*L*D ≤ 270*L*u*D+2650*L := by
  have t := Nat.mul_le_mul_left (48*u+5) (show D/12*12 ≤ D from Nat.div_mul_le_self _ _)
  rw [← Nat.mul_assoc,Nat.add_mul (48*u) 5 D,Nat.mul_assoc 48] at t
  have ul := Nat.mul_le_mul_right D hu
  have h : 53*(m-H)+17*D ≤ 270*u*D+2650 := by rw [Nat.mul_assoc 270]; omega
  calc
    _ = L * (53*(m-H)+17*D) := by ring
    _ ≤ L * (270*u*D+2650) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

theorem six_read {v W : Fin 3 → Fin m → Fin q} {hu : 0 < u} {hm : 0 < m}
    (hu' : 4 ≤ u) (rows : m = 2*u^2) (hq : q ≤ m) (hL : m ≤ 2^L)
    (hw : Lists v W) (hl : 0 < L) :
    ∀ D y, (six hu v W L hm).Packed y (48*m+D) →
      ∃ M : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑M) ∧
        q ≤ M.card + 270*L*u*D + 2650*L := by
  intro D y hp
  rw [show 48*m = 4*(2*u^2)*12 by rw [rows];ring] at hp
  obtain ⟨z,A,h,loss⟩ := simple_rooms hu (by decide : 0 < 12) rows (sixTests v W L hm).tape
    (D := D) (y := y) hp
  obtain ⟨M,inj,size⟩ := Capacity.program_six (hm := hm) (y := z) h hq hL hw hl
  have := six_loss (L := L) hu' loss
  exact ⟨M,inj,by omega⟩

end DSA.Hardness.Grid
