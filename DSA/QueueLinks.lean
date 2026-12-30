/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueuePeel

@[expose] public section

/-!
# Matching demands to original suppliers

A chain in bucket b loses its first r = ⌊2ᵇ/Q⌋ demands. Match the rest
to suppliers r positions earlier in the chain. Bin the supplier ranks
in blocks of r+1. If a demand strictly contains another supplier,
the corresponding ranks differ by at least r+1, so the two matches
cannot have the same key.
-/

namespace DSA.Queue
open Machine.Boxing

abbrev Key := ℕ × ℕ
abbrev Link := Key × Item × Item

def source (e : Link) := e.2.1
def target (e : Link) := e.2.2

def pairs (ts : Table) (Q : ℕ) (c : Chain) :=
  let b := c.length.log2
  (c.zip (c.drop (shift Q b))).map fun e => ((b,bin ts Q b e.1),e)

def skipped (Q : ℕ) (c : Chain) := c.take (shift Q c.length.log2)

def links (xs : Chain) (Q : ℕ) := (chains xs).flatMap (pairs (chains xs) Q)
def lost (xs : Chain) (Q : ℕ) := (chains xs).flatMap (skipped Q)

variable {xs c : Chain} {ts : Table} {r i Q : ℕ} {e f : Link}

theorem pairs_supply (ts : Table) (Q : ℕ) (c : Chain) :
    ((pairs ts Q c).map source).Sublist c := by
  let ys := c.drop (shift Q c.length.log2)
  change (((c.zip ys).map _).map source).Sublist c
  rw [List.map_map]
  change ((c.zip ys).map Prod.fst).Sublist c
  generalize ys = ds
  clear_value ys
  induction c generalizing ds with
  | nil => simp
  | cons i c ih =>
    cases ds with
    | nil => simp
    | cons j ds => exact (ih ds).cons_cons _

theorem pairs_demand (ts : Table) (Q : ℕ) (c : Chain) :
    skipped Q c ++ (pairs ts Q c).map target = c := by
  unfold pairs skipped
  simp only [List.map_map]
  change c.take _ ++ (c.zip (c.drop _)).map Prod.snd = _
  rw [List.map_snd_zip (by simp),List.take_append_drop]

theorem skipped_le (c : Chain) (Q : ℕ) : Q * (skipped Q c).length ≤ c.length := by
  by_cases hc : c.length = 0
  · simp [skipped,hc]
  exact (Nat.mul_le_mul_left Q (List.length_take_le _ _)).trans
    ((Nat.mul_div_le _ _).trans (Nat.log2_self_le hc))

theorem supply_sub (ts us : Table) (Q : ℕ) :
    ((us.flatMap (pairs ts Q)).map source).Sublist us.flatten := by
  induction us with
  | nil => simp
  | cons c us ih =>
    rw [List.flatMap_cons,List.map_append,List.flatten_cons]
    exact (pairs_supply ts Q c).append ih

theorem demand_perm (ts us : Table) (Q : ℕ) :
    (us.flatMap (skipped Q) ++ (us.flatMap (pairs ts Q)).map target).Perm us.flatten := by
  induction us with
  | nil => simp
  | cons c us ih =>
    have hp := List.perm_append_comm (l₁ := us.flatMap (skipped Q))
      (l₂ := (pairs ts Q c).map target)
    have hm := (hp.append_right ((us.flatMap (pairs ts Q)).map target)).append_left (skipped Q c)
    have he := (List.Perm.refl (skipped Q c ++ (pairs ts Q c).map target)).append ih
    rw [pairs_demand] at he
    rw [List.flatMap_cons,List.flatMap_cons,List.map_append,List.flatten_cons]
    simp only [List.append_assoc] at hm he ⊢
    apply hm.trans
    rw [← List.append_assoc,pairs_demand]
    exact he

theorem lost_le (hx : xs.Nodup) (Q : ℕ) : Q * (lost xs Q).length ≤ xs.length := by
  unfold lost
  conv_rhs => rw [← (chains_perm hx).length_eq]
  generalize chains xs = us
  induction us with
  | nil => simp
  | cons c us ih =>
    rw [List.flatMap_cons,List.flatten_cons,List.length_append,List.length_append,mul_add]
    exact Nat.add_le_add (skipped_le _ _) ih

theorem target_perm (hx : xs.Nodup) (Q : ℕ) :
    (lost xs Q ++ (links xs Q).map target).Perm xs :=
  (demand_perm _ _ _).trans (chains_perm hx)

theorem source_nodup (hx : xs.Nodup) (Q : ℕ) :
    ((links xs Q).map source).Nodup :=
  ((chains_perm hx).nodup_iff.mpr hx).sublist (supply_sub _ _ _)

theorem rank_distance (hc : c.Pairwise Nested) (hs : c ⊆ xs) (i r : ℕ)
    (hi : i < c.length) (hj : r+i < c.length) :
    rank xs c[r+i] + r ≤ rank xs c[i] := by
  induction r with
  | zero => simp
  | succ r ih =>
    have ht : r+i < c.length := by omega
    have hn := List.pairwise_iff_getElem.mp hc (r+i) (r+1+i) ht hj (by omega)
    have hk := rank_step hn (hs (List.getElem_mem hj))
    have hg := ih ht
    omega

structure Located (xs : Chain) (Q : ℕ) (e : Link) : Prop where
  lower : (source e).1.1 ≤ (target e).1.1
  upper : (target e).1.2.1 ≤ (source e).1.2.1
  small : e.1.1 ≤ xs.length.log2
  pool : source e ∈ Queue.pool (chains xs) e.1.1
  color : e.1.2 = bin (chains xs) Q e.1.1 (source e)
  depth : rank (Queue.pool (chains xs) e.1.1) (target e) + shift Q e.1.1 ≤
    rank (Queue.pool (chains xs) e.1.1) (source e)

theorem located (he : e ∈ links xs Q) : Located xs Q e := by
  obtain ⟨c,hc,he⟩ := List.mem_flatMap.mp he
  let b := c.length.log2
  let r := shift Q b
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
  change i < (c.zip (c.drop r)).length at hi
  have hh := hi
  rw [List.length_zip,List.length_drop] at hh
  have hi' : i < c.length := by omega
  have hj : r+i < c.length := by omega
  have hn := (chains_valid xs _ hc).1
  have hs := pool_mem hc
  simp only [List.getElem_zip,List.getElem_drop]
  have hw : c[i].1.1 ≤ c[r+i].1.1 ∧ c[r+i].1.2.1 ≤ c[i].1.2.1 := by
    rcases (Nat.le_add_left i r).eq_or_lt with h | h
    · simp [← h]
    · have h' := List.pairwise_iff_getElem.mp hn _ _ hi' hj h
      exact ⟨h'.1.le,h'.2.le⟩
  exact ⟨hw.1,hw.2,bucket_le hc,hs (List.getElem_mem hi'),rfl,rank_distance hn hs i r hi' hj⟩

theorem no_cross (he : e ∈ links xs Q) (hf : f ∈ links xs Q) (hk : e.1 = f.1) :
    ¬ Nested (target e) (source f) := by
  have a := located he
  have b := located hf
  let s := pool (chains xs) e.1.1
  let r := shift Q e.1.1
  have h₁ : rank s (target e) + r ≤ rank s (source e) := a.depth
  have h₂ : source f ∈ s := by unfold s; rw [hk]; exact b.pool
  have h₃ : rank s (source e) / (r+1) = rank s (source f) / (r+1) := by
    change bin (chains xs) Q e.1.1 (source e) = bin (chains xs) Q e.1.1 (source f)
    rw [← a.color,hk,← b.color]
  intro hn
  have h₄ := rank_step hn h₂
  have h₅ := Nat.lt_mul_div_succ (rank s (source e)) (Nat.succ_pos r)
  rw [h₃,mul_add,mul_one,Nat.succ_eq_add_one] at h₅
  have h₆ := Nat.mul_div_le (rank s (source f)) (r+1)
  omega

end DSA.Queue
