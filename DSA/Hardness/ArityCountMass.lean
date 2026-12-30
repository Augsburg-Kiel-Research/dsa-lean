/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityTimeMass
public import DSA.Hardness.ArityCountLocal

@[expose] public section

/-!
# Multiplicities at a tight snapshot

These identities allow different multiplicities for each type,
including zero. They only use the snapshot timetable.
-/

namespace DSA.Hardness.Arity
open Finset
open Head.Timed (atTime fixed due job)
open Spacing.Division (Kind live)
open Spacing.Division.Kind

variable {r : ℕ} (v : Piece r → ℕ)

def loadUnits (v : Piece r → ℕ) (s : Finset (Piece r)) := ∑ p ∈ s, units p * v p

theorem initial_units :
    ∃ H W, loadUnits v (atTime (iters r+1) 0) = 22*H + 41*v terminal + 42*W := by
  let S := (univ.image (due (h := iters r+1))).erase terminal
  have e : atTime (iters r+1) 0 = insert head (insert terminal S) := by
    rw [Head.Timed.start_set,show insert terminal S = univ.image (due (h := iters r+1))
      from insert_erase (mem_image_of_mem due (mem_univ _))]
    rfl
  have nt : terminal ∉ S := notMem_erase _ _
  have nh : head ∉ insert terminal S := by simp [S,head,Head.Timed.root,due,terminal]
  have h (p : Piece r) (hp : p ∈ S) : units p = 42 := by
    obtain ⟨hn,hp⟩ := mem_erase.mp hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    have hne : j.val ≠ iters r := fun eq => hn (congrArg due (Fin.ext eq))
    exact waiting_size ⟨j.val, by omega⟩
  refine ⟨v head,∑ p ∈ S, v p,?_⟩
  rw [loadUnits,e,sum_insert nh,sum_insert nt,terminal_size,mul_sum]
  have hsum : ∑ p ∈ S, units p*v p = ∑ p ∈ S, 42*v p :=
    sum_congr rfl fun p hp => by rw [h p hp]
  rw [hsum,show units head = 22 by rfl,Nat.add_assoc]

theorem fixed_units (i : Stage r) :
    ∃ A W, loadUnits v (fixed i) = 21*A + 42*W +
        (if i.val < iters r then 41*v terminal else 0) ∧ (i.val = iters r → W=0) := by
  let S := (fixed i).erase terminal
  have h (p : Piece r) (hp : p ∈ S) :
      units p = 21 ∨ units p = 42 ∧ i.val < iters r := by
    obtain ⟨hne,hp⟩ := mem_erase.mp hp
    simp only [fixed, mem_union, mem_image, mem_Iio, mem_Ioi] at hp
    rcases hp with (⟨j,_,rfl⟩ | ⟨j,_,rfl⟩) | ⟨j,hj,rfl⟩
    · exact .inl rfl
    · exact .inl rfl
    have ne : j.val ≠ iters r := fun eq => hne (congrArg due (Fin.ext eq))
    exact .inr ⟨waiting_size ⟨j.val,by omega⟩,by omega⟩
  let A (p : Piece r) := if units p = 21 then v p else 0
  let W (p : Piece r) := if units p = 42 then v p else 0
  have eq : loadUnits v S = 21*(∑ p ∈ S, A p) + 42*(∑ p ∈ S, W p) := by
    rw [loadUnits, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    rcases h p hp with e | ⟨e,_⟩ <;> simp [e,A,W]
  refine ⟨∑ p ∈ S, A p, ∑ p ∈ S, W p, ?_, ?_⟩
  · rw [← eq,loadUnits,loadUnits]
    split
    · next hi =>
      have he := add_sum_erase (fixed i) (fun p => units p*v p) ((terminal_fixed i).mpr hi)
      rw [terminal_size, Nat.add_comm] at he
      exact he.symm
    · next hi =>
      have nt := mt (terminal_fixed i).mp hi
      simp only [S, erase_eq_of_notMem nt,Nat.add_zero]
  · intro hi
    refine sum_eq_zero fun p hp => ?_
    have := h p hp
    exact ite_eq_right (by omega)

theorem load_before (i : Stage r) :
    loadUnits v (atTime (iters r+1) (5*i.val)) =
    loadUnits v (fixed i) + 22*v (current i) + (41+bonus i)*v (due i) := by
  rw [loadUnits,Head.Timed.before, sum_insert, sum_insert (Head.Timed.due_not_mem i)]
  · change units (current i) * v (current i) + ((41+bonus i)*v (due i) + loadUnits v (fixed i)) = _
    rw [current_size]
    omega
  · rw [mem_insert]
    exact not_or.mpr ⟨Head.Timed.current_ne i,Head.Timed.current_not_mem i⟩

theorem load_during (i : Stage r) (z : Fin 5) :
    loadUnits v (atTime (iters r+1) (5*i.val+1+z.val)) =
    loadUnits v (fixed i) + ∑ k ∈ live z, size i k*v (part i k) := by
  have hd : Disjoint ((live z).image (part i)) (fixed i) := by
    refine disjoint_left.mpr ?_
    intro p hp
    obtain ⟨k,_,rfl⟩ := mem_image.mp hp
    exact Head.Timed.job_not_mem i k
  have inj : Function.Injective (part i) := fun k l e => by simpa [part,job] using e
  rw [loadUnits,during,sum_union hd,sum_image inj.injOn,Nat.add_comm]
  rfl

theorem merge_units (i : Stage r) (ht : v terminal = 1)
    (pre : loadUnits v (atTime (iters r+1) (5*i.val)) = 21*r)
    (post : loadUnits v (atTime (iters r+1) (5*i.val+1)) = 21*r) :
    MergeMass r (v (current i)) (v (part i parent)) := by
  obtain ⟨A,W,e,hW⟩ := fixed_units v i
  rw [load_before,e] at pre
  rw [show 5*i.val+1 = 5*i.val+1+(0 : Fin 5).val by rfl,load_during,e] at post
  simp only [live, sum_singleton, size] at post
  by_cases hi : i.val < iters r
  · simp only [bonus,hi,ite_true,ht] at pre post
    exact ⟨A,W+v (due i),by omega,.inl ⟨A,W,by omega⟩⟩
  have he : i.val = iters r := by omega
  have eq : due i = terminal := congrArg due (Fin.ext he)
  simp only [bonus,hi,ite_false,hW he,eq,ht] at pre post
  exact ⟨A,0,by omega,.inr ⟨rfl,by omega⟩⟩

end DSA.Hardness.Arity
