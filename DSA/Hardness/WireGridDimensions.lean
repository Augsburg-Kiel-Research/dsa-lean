/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireGridTransfer
public import DSA.Hardness.WireFillPromise

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM


namespace GridProgram
open GridPadding

def slots (M : ℕ) := 56*bits M*rows M + 12*side M + 18

structure Dimensions {ι : Type} [Fintype ι] (P : Prefix ι) (K N : ℕ) : Prop where
  size : SizeBound P K
  linear : 20*Fintype.card ι ≤ K ∧ K ≤ 60*Fintype.card ι
  stop : P.T+1 = N
  slots : N ≤ Fintype.card ι
  count : P.heights.card ≤ 5*Nat.clog 2 K + 6
  maximum : ∃ w : ℕ, 1 ≤ w ∧ P.heightBound w ∧
    w*Nat.clog 2 K ≤ 39*K ∧ w*(Nat.clog 2 K)^2 ≤ 128*K

private theorem numeric {m d L K : ℕ} (s : Grid.Scale m d L)
    (peak : K = 4*(2*d^2)*(420*L*3^d)) :
    let n := (56*L+25)*m+1
    let N := 56*L*m + 12*d + 18
    let w := 4*(420*L*3^d)
    20*n ≤ K ∧ K ≤ 60*n ∧ N ≤ n ∧ d ≤ Nat.clog 2 K ∧
    1 ≤ w ∧ w*Nat.clog 2 K ≤ 39*K ∧ w*(Nat.clog 2 K)^2 ≤ 128*K := by
  intro n N w
  have hb : 1680*m*L ≤ K ∧ K ≤ 3360*m*L := peak.symm ▸ s.large_peak
  have lm := Nat.mul_le_mul_right m s.bits_ge
  have dl := s.levels
  have ml := s.size
  have dm : d ≤ m := by
    rw [s.rows_eq]
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) d).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have lo : 2*m ≤ K := by
    apply le_trans _ hb.1
    rw [Nat.mul_assoc,Nat.mul_comm m]
    omega
  obtain ⟨hl,hu⟩ := s.log_bounds lo hb.2
  have lw := s.bits_le
  have pos := s.bits_pos
  refine ⟨?_,?_,?_,by omega,by change 0 < w; unfold w; positivity,?_,
    (s.maximum_bounds peak lo hb.2).2⟩
  · unfold n
    rw [Nat.add_mul, Nat.mul_assoc]
    have h := hb.1
    rw [Nat.mul_assoc,Nat.mul_comm m] at h
    omega
  · unfold n
    rw [Nat.add_mul,Nat.mul_assoc]
    have h := hb.2
    rw [Nat.mul_assoc,Nat.mul_comm m] at h
    omega
  · unfold N n
    rw [Nat.add_mul]
    omega
  · have h : d ≤ d^2 := Nat.le_self_pow (by decide : 2 ≠ 0) d
    calc
      _ ≤ w*(16*d^2) := Nat.mul_le_mul_left w (by omega)
      _ = 8*K := by rw [peak]; unfold w; ring
      _ ≤ _ := by omega

private theorem dimensions_of {m d L K : ℕ} (s : Grid.Scale m d L)
    {ι : Type} [Fintype ι] (P : Prefix ι)
    (peak : K = 4*(2*d^2)*(420*L*3^d)) (hp : P.input.peak = K)
    (jobs : Fintype.card ι = (56*L+25)*m+1)
    (slots_eq : P.T+1 = 56*L*m+12*d+18) (count : P.heights.card = 5*d+6)
    (max : P.heightBound (4*(420*L*3^d))) :
    Dimensions P K (56*L*m+12*d+18) := by
  obtain ⟨lo,hi,st,hlog,wp,wl,ws⟩ := numeric s peak
  exact ⟨⟨by omega,by omega,hp,by omega⟩,⟨by omega,by omega⟩,slots_eq,
    by omega,by omega,_,wp,max,wl,ws⟩

theorem dimensions {M V : ℕ} (F : Formula M V) (pos : 0 < M) :
    Dimensions (largeOutput F pos) (largePeak M) (slots M) := by
  let s := GridPadding.scale pos
  let v := Triples.values (extra M) F
  let W := witnesses (extra M) F
  exact dimensions_of s (largeOutput F pos) rfl (large_exact_peak F pos) (s.large_jobs v W)
    (s.large_slots v W) (s.large_distinct v W) (s.large_max v W).1

end GridProgram
end DSA.Hardness.Wire
