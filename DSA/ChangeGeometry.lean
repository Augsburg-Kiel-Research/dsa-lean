/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeScale

@[expose] public section

/-!
# Grid coordinates, loads in one strip and the start-slot reduction
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {X : Instance ι} {y : ι → ℝ} {S A : Finset ι}
    {w v : ι → ι → ℝ} {B H : ℝ} {i j : ι}


theorem total_subset (h : A ⊆ S) : total X A ≤ total X S :=
  sum_le_sum_of_subset_of_nonneg h (fun i _ _ => (X.height_pos i).le)

theorem at_starts [Fintype ι] (hb : 0 ≤ B)
    (h : ∀ t ∈ univ.image X.start, total X (active X A t) ≤ B) :
    ∀ t, total X (active X A t) ≤ B := by
  intro t
  by_cases hn : (active X A t).Nonempty
  · obtain ⟨i,hi,hm⟩ := exists_max_image _ X.start hn
    apply le_trans _ (h _ (mem_image_of_mem _ (mem_univ i)))
    apply total_subset
    intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1,hm _ hj,
      (mem_filter.mp hi).2.1.trans_lt (mem_filter.mp hj).2.2⟩
  · simpa [not_nonempty_iff_eq_empty.mp hn,total] using hb

theorem fiber_bound {α : Type} [DecidableEq α] {F : Finset α} {f : ι → α} (hf : ∀ i ∈ A, f i ∈ F)
    (hh : ∀ c ∈ F, total X (A.filter fun i => f i = c) ≤ B) : total X A ≤ F.card*B := by
  unfold total
  rw [← sum_fiberwise_of_maps_to hf, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ hh

namespace Scale
variable {p : Params} {s b : ℕ} (q : Scale p s b)

def index (y : ι → ℝ) (i : ι) := ⌊y i/q.v⌋₊
def line (y : ι → ℝ) (i : ι) := q.index y i / s
def col (y : ι → ℝ) (i : ι) : Fin s := ⟨q.index y i % s,Nat.mod_lt _ q.pos⟩

theorem split (y : ι → ℝ) (i : ι) :
    (q.col y i).val + s * q.line y i = q.index y i :=
  Nat.mod_add_div _ _

theorem floor (hy : X.Fits y H) (i : ι) :
    q.index y i * q.v ≤ y i ∧ y i < (q.index y i+1)*q.v := by
  have hp := q.vp
  exact ⟨(le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (hy.bottom i) hp.le)),
    (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)⟩

theorem index_bound (hy : X.Fits y H) (i : ι) : (q.index y i:ℝ) ≤ H*q.L*s := by
  have h := (q.floor hy i).1
  have ht := hy.top i
  have hL := q.positive
  have hs := q.pos
  have hh : q.index y i*q.v ≤ H := by linarith [X.height_pos i]
  unfold v at hh
  field_simp at hh
  linarith

theorem line_bound (hy : X.Fits y H) (i : ι) : q.line y i ≤ ⌊H*q.L⌋₊ := by
  have h : (s:ℝ)*q.line y i ≤ q.index y i := by
    exact_mod_cast (show s * q.line y i ≤ q.index y i by
      have := q.split y i; omega)
  apply Nat.le_floor
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr q.pos)
  linarith [q.index_bound hy i]

theorem index_mono (h : y i ≤ y j) : q.index y i ≤ q.index y j :=
  Nat.floor_mono (div_le_div_of_nonneg_right h q.vp.le)

theorem large (hy : X.Fits y H) (h : Arc X y i j) (hi : q.v < X.height i) :
    q.index y i < q.index y j := by
  rcases (q.index_mono h.2.le).eq_or_lt with he|hl
  · have hh := (q.floor hy i).1
    rw [he] at hh
    linarith [(q.floor hy j).2,h.order hy]
  · exact hl

variable [Fintype ι]

def items (X : Instance ι) (y : ι → ℝ) (r : ℕ) :=
  univ.filter fun i => q.line y i = r ∧ X.height i ≤ q.v

theorem mem {r : ℕ} : i ∈ q.items X y r ↔ q.line y i = r ∧ X.height i ≤ q.v := by
  simp [items]

theorem spatial (X : Instance ι) (y : ι → ℝ) (r : ℕ) :
    Spatial (q.items X y r) y (q.col y) := by
  intro i hi j hj hc
  by_contra! h
  have hh := q.index_mono h.le
  have h₁ := q.split y i
  have h₂ := q.split y j
  rw [(q.mem.mp hi).1] at h₁
  rw [(q.mem.mp hj).1] at h₂
  change (q.col y i).val < (q.col y j).val at hc
  omega

theorem column (hy : X.Fits y H) {r : ℕ} {t : ℚ} (ha : A ⊆ active X (q.items X y r) t)
    (c : Fin s) : total X (A.filter fun i => q.col y i = c) ≤ 2*q.v := by
  let l := ((c.val + s*r : ℕ):ℝ)*q.v
  suffices l + total X (A.filter fun i => q.col y i = c) ≤ l + 2*q.v by linarith
  apply Contact.between hy _ (t := t) (fun i hi =>
    (mem_filter.mp (ha (mem_filter.mp hi).1)).2) (by linarith [q.vp])
  intro i hi
  obtain ⟨hi,hc⟩ := mem_filter.mp hi
  obtain ⟨hr,hh⟩ := q.mem.mp (mem_filter.mp (ha hi)).1
  have he := q.split y i
  rw [hr,hc] at he
  unfold l
  rw [he]
  exact ⟨(q.floor hy i).1,by linarith [(q.floor hy i).2]⟩

end Scale
end
end DSA.Batch.Change
