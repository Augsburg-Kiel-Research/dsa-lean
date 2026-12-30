/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueTransfer

@[expose] public section

namespace DSA.Queue.Global
open Machine Layer Finset
open Machine.Boxing (Item item)

/-! The number of queue labels is polynomial even when the peak is
exponential in d. For clarity the bound is factored by label component. -/

variable {n d : ℕ} {X : Instance (Fin n)} {w : Fin n → ℕ} {q : Task}

def labelBound (k p l : ℕ) :=
  k * (p * ((blocks (p,0)+1) * ((l+1) * (2 * denom (p,0)))))

def classesPoly (d : ℕ) := 150323855360001 * (4*d)^2 * (4*d+1)
def bitsPoly (d : ℕ) := 18350088194 * (4*d) * (4*d+1)
def queueBound (d : ℕ) := labelBound (classesPoly d) (64 * classesPoly d * d) (bitsPoly d)

theorem labelBound_mono {k k' p p' l l' : ℕ}
    (hk : k ≤ k') (hp : p ≤ p') (hl : l ≤ l') :
    labelBound k p l ≤ labelBound k' p' l' := by
  have hb : blocks (p,0) ≤ blocks (p',0) := Nat.mul_le_mul_left _
    (Nat.succ_le_succ (Nat.mul_le_mul_left _ hp))
  have hg : denom (p,0) ≤ denom (p',0) := Nat.mul_le_mul (Nat.mul_le_mul hp hp) hb
  exact Nat.mul_le_mul hk (Nat.mul_le_mul hp (Nat.mul_le_mul (Nat.succ_le_succ hb)
    (Nat.mul_le_mul (Nat.succ_le_succ hl) (Nat.mul_le_mul_left _ hg))))

theorem Ready.count (h : Ready (task X d)) (hw : X.Integral w) :
    (univ.image (label (task X d))).card ≤
      labelBound (univ.image X.height).card (steps (task X d)) (2*⌈X.peak⌉₊).log2 := by
  let q := task X d
  let p := steps q
  let T := (classes q).toFinset ×ˢ (range p ×ˢ
    (range (blocks (p,0)+1) ×ˢ (range ((2*⌈X.peak⌉₊).log2+1) ×ˢ range (2 * denom (p,0)))))
  have hs : univ.image (label q) ⊆ T := by
    intro z hz
    obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,ho⟩ := h.at_size (record_mem q u)
    have hb := (h.catalog ha).bound _ ho
    have hu : 1 ≤ size (job (record q u)) := by
      change 1 ≤ h.output.height u
      rw [h.supply_height]
      exact hw.unit _
    have ht : (plan q (size (job (record q u)))).2 ≤ 2*⌈X.peak⌉₊ := by
      change ⌊Machine.peak (Machine.rows X) / _⌋₊ ≤ _
      rw [peak_eq]
      have hh := Nat.floor_mono (div_le_self X.peak_nonneg hu)
      exact hh.trans (Nat.floor_le_ceil _ |>.trans (by omega))
    exact mem_product.mpr ⟨List.mem_toFinset.mpr ha,mem_product.mpr ⟨mem_range.mpr hb.level,
      mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hb.bucket),mem_product.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le (hb.rank.trans (log_mono ht))),mem_range.mpr hb.bin⟩⟩⟩⟩
  apply (card_le_card hs).trans
  simp only [T,card_product,card_range,List.toFinset_card_of_nodup (classes_nodup _)]
  rw [classes_length]
  exact le_rfl

theorem Ready.count_poly (h : Ready (task X d)) (hw : X.Integral w)
    (hk : (univ.image X.height).card ≤ 150323855360001 * (4*d)^2 * ((4*d).log2+1))
    (hl : (2*⌈X.peak⌉₊).log2 ≤ 18350088194 * (4*d) * ((4*d).log2+1)) :
    (univ.image (label (task X d))).card ≤ queueBound d := by
  have hb := Nat.succ_le_succ (Nat.log2_le_self (4*d))
  have hc : (univ.image X.height).card ≤ classesPoly d :=
    hk.trans (Nat.mul_le_mul_left _ hb)
  refine (h.count hw).trans (labelBound_mono hc ?_ (hl.trans (Nat.mul_le_mul_left _ hb)))
  rw [steps,classes_length]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)

end DSA.Queue.Global
