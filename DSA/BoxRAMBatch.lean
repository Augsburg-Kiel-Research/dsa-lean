/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMLayout
public import DSA.BoxRAMStripSort

@[expose] public section

namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

open Box (Cohort cohort)

structure Buffer (B : ℕ) (m : Mem) (d : ℕ) (xs : List ℕ) : Prop extends Vector m d xs where
  bound : ∀ i ∈ xs, i ≤ B

theorem Grew.buffer (h : Grew S m t k) (hx : Buffer B m d xs) (hd : ¬ S d := by decide) :
    Buffer B t d xs := ⟨h.vector hx.toVector hd,hx.bound⟩

theorem Buffer.paste (h : Buffer B m a xs) (h' : Buffer B m b ys) (I : Words)
    (hd : Slot d := by decide) (he : Fit (length a + length b) := by decide)
    (hf : ((append (vector a) (vector b)).part (reg 1)).fit = true := by decide) :
    Produces B I (paste a b d) m (tabCost (xs.length+ys.length) 2)
      (dest d) (fun u => Buffer B u d (xs++ys)) :=
  (paste_spec h.toVector h'.toVector h.bound h'.bound I hd he hf).done
    fun _ _ ht => ⟨ht,fun i hi => (List.mem_append.mp hi).elim (h.bound i) (h'.bound i)⟩

theorem Params.box (h : Params B W n b s X l r m) : b ≤ B :=
  ((Nat.le_mul_of_pos_right _ h.sp).trans h.product).trans h.space

structure Batch (B a : ℕ) (z : Cohort ℕ) (t : Mem) : Prop where
  reserve : Buffer B t 156 z.residual
  packed : Buffer B t 162 (ordCode a z.ordinary)
  index : t 160 = a + z.ordinary.length

def batch := extremes ▷ cursors ▷ stripSort ▷ layoutGroups

theorem batch_spec (h : Params B W n b s X l r m) (hx : Vector m 146 xs)
    (hl : Labels n xs) (hd : xs.Nodup) (hs : 2+2*xs.length ≤ W)
    (ha : m 160 = a) (hg : a+xs.length ≤ B) (I : Words) :
    Produces B I batch m (1000*traffic W xs.length) (zone 150 162) (Batch B a (cohort X b s xs)) := by
  let ps := transcript X b s xs
  let z := cohort X b s xs
  have hp := transcript_perm X h.bp h.sp hd
  have hy : Labels n (Strips.rest X b s xs) := rest_labels X b s hl
  have hlen : ps.length ≤ xs.length := by
    have hh := hp.length_eq
    rw [List.length_map] at hh
    exact hh.le.trans (Strips.lengths _ _ _ _)
  have hps (p : ℕ × ℕ) (hp' : p ∈ ps) : p.1 < n ∧ p.2 < W := by
    have hh := (Strips.trace_range _ _ _ _ _ _ _ hp').2
    have := Strips.lengths X b s xs
    exact ⟨hy _ (hp.mem_iff.mp (List.mem_map.mpr ⟨_,hp',rfl⟩)),by omega⟩
  have hpz : (z.residual ++ z.ordinary.flatten).Perm xs :=
    Box.group_perm h.bp h.sp _ _ _
  have hv := hl.perm hpz
  have hn : z.ordinary.flatten.length ≤ xs.length := by
    have hh := hpz.length_eq
    rw [List.length_append] at hh
    omega
  have hd' := (List.nodup_append.mp (hpz.nodup_iff.mpr hd)).2.1
  have hw : ∀ i ∈ z.ordinary.flatten, i ≤ B :=
    h.small (fun i hi => hv i (List.mem_append_right _ hi))
  have hr : ∀ i ∈ z.residual, i ≤ B :=
    h.small (fun i hi => hv i (List.mem_append_left _ hi))
  have ht := traffic_le (W:=W) hlen
  have ht' := traffic_len W xs.length
  refine (extremes_spec h hx hl I).step (by unfold zone;omega) (by omega) ?_
  intro m₁ g₁ y₁
  have p₁ := h.next g₁ (by unfold zone;omega)
  refine (cursors_spec p₁ y₁ hl hd hs I).step
    (by unfold zone changes dest;omega) (by omega) ?_
  intro m₂ g₂ y₂
  have p₂ := p₁.next g₂ (by unfold changes dest;omega)
  change Vector m₂ 158 (pairWords ps) at y₂
  refine (stripSort_spec p₂ y₂ hps I).step (by unfold zone dest;omega) (by omega) ?_
  intro m₃ g₃ y₃
  change Vector m₃ 161 (((byStrip X).order.sort (transcript X b s xs)).map Prod.fst) at y₃
  rw [sorted_transcript X h.bp h.sp hd] at y₃
  change Vector m₃ 161 z.ordinary.flatten at y₃
  have ha' := g₃.reg (g₂.reg (g₁.reg ha))
  have hp' := regular_cohort X h.bp s xs
  have hg' : a+z.ordinary.flatten.length ≤ B := by omega
  have hbc := g₃.reg p₂.rows
  have hy' := g₃.vector (g₂.vector y₁.reserve (by decide)) (by decide)
  have hdsc := groupCode_spec y₃ hd' hp' h.bp ha' hbc hw hg' h.box I
  refine (layoutGroups_spec y₃ hd' hp' h.bp ha' hbc hw hg' h.box I).weaken
    (by omega) (by unfold zone dest;omega) ?_
  exact fun _ hh h' => ⟨⟨hh.vector hy' (by decide),hr⟩,⟨h'.1,hdsc.bound⟩,h'.2⟩

end DSA.RAM.UnitHeap
