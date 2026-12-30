/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMOrderPower

@[expose] public section

namespace DSA.RAM.Peak.Order
open Exact Exact.Term Block
open scoped DSA.RAM.Block

open DSA.Parameters Finset

variable {B D p : ℕ} {I : Words} {m : Mem}

def partialSum (S p : ℕ) := 1 + ∑ j ∈ range (p+1), count S j

theorem partial_bound (S : ℕ) (hp : p ≤ D+1) : partialSum S p ≤ destinations D S := by
  apply Nat.add_le_add_left
  exact sum_le_sum_of_subset (range_mono (Nat.succ_le_succ hp))

theorem count_bound (S p : ℕ) : count S p ≤ partialSum S p := by
  unfold partialSum
  rw [sum_range_succ]
  omega

structure Current (D p : ℕ) (m : Mem) : Prop where
  degree : m 12 = D
  levels : m 14 = classes D
  scale : m 15 = base D
  ratio : m 16 = 2*(base D)^49
  number : m 17 = count (base D) p
  total : m 18 = partialSum (base D) p

def step := set (.lit 17) (reg 17 * reg 16) ▷ set (.lit 18) (reg 18 + reg 17)
def addCounts := scan 70 (reg 12 + E.lit 1) step
def countsCost (D : ℕ) := 1+((D+1)*(2+1+1)+1)

/-- The parameter generator touches only cells 12–19 and 70. -/
def Frame (m t : Mem) := ∀ j, (j < 12 ∨ 19 < j) → j ≠ 70 → t j = m j

theorem Frame.trans {u t : Mem} (h : Frame m u) (g : Frame u t) : Frame m t :=
  fun i hi hp => (g i hi hp).trans (h i hi hp)

theorem Current.next (I : Words) (h : Current D p m) (hp : p < D+1)
    (hb : destinations D (base D) ≤ B) (he : m 70 = p) :
    ∃ t, Runs B I step m t 2 ∧ t 70 = p ∧ Current D (p+1) (write t 70 (p+1)) ∧ Frame m t := by
  let S := base D
  have hc : count S p * (2*S^49) = count S (p+1) := by
    rw [count,count,pow_succ _ p,mul_assoc]
  have hs : partialSum S p + count S (p+1) = partialSum S (p+1) := by
    unfold partialSum
    rw [sum_range_succ _ (p+1),add_assoc]
  have ht := (partial_bound S hp).trans hb
  have hg := (((register (B := B) (I := I) h.number).mul (register h.ratio)).eq hc).assign 17
    ((count_bound S (p+1)).trans ht)
  let u := write m 17 (count S (p+1))
  have hu : u 18 = partialSum S p := (write_ne (by decide) _ _).trans h.total
  have hu' : u 17 = count S (p+1) := write_eq ..
  have hw := (((register (B := B) (I := I) hu).add (register hu')).eq hs).assign 18 ht
  have hh := hg.seq hw
  refine ⟨_,hh,by simp [write,u,he],?_,?_⟩
  · constructor <;> simp [u,write,S,h.degree,h.levels,h.scale,h.ratio]
  intro j hj _
  unfold u
  rw [write_ne (by omega),write_ne (by omega)]

theorem counts_frame (I : Words) (h : Current D 0 m)
    (hb : destinations D (base D) ≤ B) (hd : D+1 ≤ B) :
    ∃ t, Runs B I addCounts m t (countsCost D) ∧ Current D (D+1) t ∧ Frame m t := by
  let R (p : ℕ) (t : Mem) := t 70 = p ∧ Current D p t ∧ Frame m t
  have init : R 0 (write m 70 0) := by
    refine ⟨write_eq ..,?_,fun j _ hj => write_ne hj _ _⟩
    constructor <;> simp [write,h.degree,h.levels,h.scale,h.ratio,h.number,h.total]
  have body (p : ℕ) (hp : p < D+1) (u : Mem) (hu : R p u) :
      ∃ t, Runs B I step u t 2 ∧ t 70 = p ∧ R (p+1) (write t 70 (p+1)) := by
    obtain ⟨_,ht,he,hc,hf⟩ := hu.2.1.next I hp hb hu.1
    refine ⟨_,ht,he,write_eq ..,hc,?_⟩
    intro j hj hj'
    rw [write_ne hj',hf j hj hj',hu.2.2 j hj hj']
  obtain ⟨_,ht,_,hc⟩ := scanning (b := reg 12 + E.lit 1) R
    (fun _ _ _ a => ⟨a.1,(register a.2.1.degree).add (lit 1)⟩) hd body init
  exact ⟨_,ht,hc⟩

theorem counts_run (I : Words) (h : Current D 0 m)
    (hb : destinations D (base D) ≤ B) (hd : D+1 ≤ B) :
    ∃ t, Runs B I addCounts m t (countsCost D) ∧ Current D (D+1) t := by
  obtain ⟨t,ht,he,_⟩ := counts_frame I h hb hd
  exact ⟨t,ht,he⟩

end DSA.RAM.Peak.Order
