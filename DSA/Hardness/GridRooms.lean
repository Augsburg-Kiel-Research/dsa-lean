/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.GridCollect
public import DSA.Hardness.GridChambers
public import DSA.Hardness.GridFence
public import DSA.Hardness.GridOutput
import Mathlib.Tactic.Choose

@[expose] public section

/-!
# From a placement of the array to a family of test rooms

The omitted parents are charged once at the beginning. All subsequent
losses come from vacant cells, with the same bound as for one strip.
-/

namespace DSA.Hardness.Grid
open Finset

variable {ι R I : Type} [Fintype ι] [Fintype R] [Fintype I] {d b D m H K T : ℕ}

theorem Band.suffix {B : Band ι H} {hb : 0 < b} {S : Prefix I}
    {z : (build R d b hb).J ⊕ I → ℕ}
    (hp : (middle R d b hb S).Packed z H) (h : B.Safe (middle R d b hb S) z)
    (hm : m = rooms R d)
    (hK : K = Fintype.card R*(7*b*3^d)) (hH : H = K+T)
    (total : H = B.walls.card + K + D)
    (short : ∀ i, (B.c i).span < 2*(7*b*3^d))
    (root : ∀ i, ∃ r, z (middleParent R d hb S r).val ∈ Ico (B.c i).lo (B.c i).hi) :
    ∃ A : Finset ℕ, Capacity S (fun j => z (.inr j)) A m D (7*b) ∧
      Fintype.card ι * ((3^d+1)/2) ≤ A.card + D + (d*(120*D))/b := by
  subst H
  let P := (build R d b hb).P
  have sp := specification R d hb
  have hl := ((P.splice_packed_iff S sp.uniform).mp hp).1
  have safe : B.Safe P (z ∘ Sum.inl) :=
    ⟨fun i j => h.endpts i (.inl j),fun j => h.free (.inl j)⟩
  obtain ⟨A,g,ha⟩ := B.exact_chambers R d b hb hK total _ hl safe short root
  have ht : K+T = B.walls.card + Fintype.card P.Last*(7*b) + D := by
    have e : Fintype.card P.Last = Fintype.card R*3^d := sp.terminals
    rw [e,show Fintype.card R*3^d*(7*b) = K by rw [hK]; ring]
    exact total
  obtain ⟨A',he,hc⟩ := Band.collect (P := P) (S := S) hp h sp.uniform (by omega)
    (hm.trans sp.red.symm) ht A g
  exact ⟨A',hc,by rw [he]; exact ha⟩

namespace Scale

variable {a L : ℕ} (s : Scale m d L)

theorem read_rooms (hb : 0 < b) (ha : 0 < a) (he : 7*b*3^d = 2*a) (S : Prefix I)
    {y : Job d ((build (Block d) d b hb).J ⊕ I) → ℕ}
    (hp : (tape s.pos ha (data hb he S)).Packed y (4*(2*d^2)*a+D)) :
    ∃ (z : I → ℕ) (A : Finset ℕ), Capacity S z A m D (7*b) ∧
      m ≤ A.card + ((48*d+5)*(D/a)+50)*((3^d+1)/2) + D + (d*(120*D))/b := by
  obtain ⟨U,loss,ok⟩ := isolated_sharp hp
  choose l r bound using fun i : ↥U => ok i.val i.property
  obtain ⟨B,h,hw,short,hit⟩ := chamber_data hp U l r bound
  let K := 2*(2*d^2)*a
  have size : K = Fintype.card (Block d)*(7*b*3^d) := by
    rw [block_card,he]; unfold K; ring
  have total : 4*(2*d^2)*a+D = B.walls.card+K+D := by rw [hw]; unfold K; ring
  have init (i : ↥U) : ∃ t, (y ∘ test) (middleParent (Block d) d hb S t).val ∈
      Ico (B.c i).lo (B.c i).hi := ⟨i.val,hit i⟩
  obtain ⟨A,cap,hA⟩ := Band.suffix (R := Block d) (d := d) (hb := hb) (S := S)
    (restrict hp) h s.rooms_eq size (T := K+D) (by unfold K; ring)
    total (by rw [he]; exact short) init
  rw [Fintype.card_coe] at hA
  have c := Nat.mul_le_mul_right ((3^d+1)/2) (show 2*d^2 ≤
    U.card + ((48*d+5)*(D/a)+50) by omega)
  rw [Nat.add_mul,← s.rows] at c
  exact ⟨_,A,cap,by omega⟩

end Scale
end DSA.Hardness.Grid
