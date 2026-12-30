/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeIntervals

@[expose] public section

/-!
# Simultaneous binary choices

Process a shortest remaining block last. On the untouched pair of runs,
all earlier decisions are identical. Keeping the less numerous bit
halves the number of consistent words at each covered time.
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

variable {β σ : Type} [Fintype σ]

abbrev Pick := ℕ × Bool

structure Blocks (β σ : Type) [Fintype σ] where
  times : Finset ℚ
  word : ℚ → σ → Bool
  col : β → σ
  full : β → Finset ℚ
  pair : β → ℕ → Finset ℚ
  run : β → Pick → Finset ℚ
  K : Finset ℕ
  many : 4*Fintype.card σ < K.card

namespace Blocks
variable (B : Blocks β σ)

structure Valid (E : Finset β) : Prop where
  full : ∀ i ∈ E, Interval B.times (B.full i)
  disjoint : ∀ i ∈ E, ∀ j ∈ E, B.col i = B.col j → ∀ t ∈ B.full i, t ∈ B.full j → i = j
  pair : ∀ i ∈ E, ∀ k ∈ B.K, Interval B.times (B.pair i k) ∧ B.pair i k ⊆ B.full i
  unique : ∀ i ∈ E, ∀ k ∈ B.K, ∀ l ∈ B.K, ∀ t ∈ B.pair i k, t ∈ B.pair i l → k = l
  run : ∀ i ∈ E, ∀ p : Pick, p.1 ∈ B.K → Interval B.times (B.run i p) ∧
    B.run i p ⊆ B.pair i p.1 ∧ ∀ t ∈ B.run i p, B.word t (B.col i) = p.2
  nonempty : ∀ i ∈ E, ∀ k ∈ B.K, (B.pair i k).Nonempty

def words := B.times.image B.word

def seen (A : Finset β) (f : β → Pick) (t : ℚ) :=
  A.filter fun i => t ∈ B.run i (f i)

def pool (A : Finset β) (f : β → Pick) (t : ℚ) :=
  B.words.filter fun u => ∀ i ∈ B.seen A f t, u (B.col i) = (f i).2

def Invariant (A : Finset β) (f : β → Pick) :=
  (∀ i ∈ A, (f i).1 ∈ B.K) ∧ ∀ t ∈ B.times,
    (B.pool A f t).card * 2^(B.seen A f t).card ≤ B.words.card

omit [Fintype σ] in
theorem cheaper (C : Finset (σ → Bool)) (s : σ) :
    ∃ b : Bool, 2 * (C.filter fun u => u s = b).card ≤ C.card := by
  have he := card_filter_add_card_filter_not (s := C) (fun u => u s = true)
  have hcmp : (C.filter fun u => ¬ u s = true) = C.filter fun u => u s = false := by
    ext u; cases h : u s <;> simp [h]
  rw [hcmp] at he
  by_cases hb : 2 * (C.filter fun u => u s = true).card ≤ C.card
  · exact ⟨true,hb⟩
  · exact ⟨false,by omega⟩

variable {B} {E A : Finset β} {f : β → Pick}

theorem extend (hv : B.Valid E) (i : β) (hi : i ∈ E) (ha : A ⊆ E) (hn : i ∉ A)
    (hmin : ∀ j ∈ A, (B.full i).card ≤ (B.full j).card) (hf : B.Invariant A f) :
    ∃ g, B.Invariant (insert i A) g := by
  obtain ⟨k,hk,hfree⟩ := free_pair (B.full i) (hv.full i hi) A B.col B.full
    (fun j => B.run j (f j))
    (fun j hj => ⟨hv.full _ (ha hj),hmin j hj⟩)
    (fun j hj z hz => hv.disjoint _ (ha hj) _ (ha hz))
    (fun j hj => by
      obtain ⟨h₁,h₂,_⟩ := hv.run j (ha hj) (f j) (hf.1 j hj)
      exact ⟨h₁,h₂.trans (hv.pair j (ha hj) _ (hf.1 j hj)).2⟩)
    B.K (B.pair i) (hv.pair _ hi) (hv.unique _ hi) B.many
  obtain ⟨x,hx⟩ := hv.nonempty _ hi k hk
  obtain ⟨b,hb⟩ := cheaper (B.pool A f x) (B.col i)
  let g : β → Pick := fun j => if j = i then (k,b) else f j
  have he : g i = (k,b) := by simp [g]
  have hg (j : β) (hj : j ∈ A) : g j = f j := ite_eq_right (fun h : j = i => hn (h ▸ hj))
  refine ⟨g,?_,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · rw [he]; exact hk
    · rw [hg _ hj]; exact hf.1 _ hj
  intro t ht
  have hs : B.seen A g t = B.seen A f t := by
    exact filter_congr fun j hj => by rw [hg _ hj]
  have hs' : B.seen (insert i A) g t =
      if t ∈ B.run i (k,b) then insert i (B.seen A f t) else B.seen A f t := by
    unfold seen at hs ⊢
    rw [filter_insert,hs,he]
  have sub : B.pool (insert i A) g t ⊆ B.pool A f t := by
    intro u hu
    obtain ⟨hu,hcond⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨hu,fun j hj => ?_⟩
    rw [← hg _ (mem_filter.mp hj).1]
    apply hcond
    rw [hs']
    split
    · exact mem_insert_of_mem hj
    · exact hj
  rw [hs']
  split
  · rename_i ht'
    have hnot : i ∉ B.seen A f t := fun h => hn (mem_filter.mp h).1
    rw [card_insert_of_notMem hnot,pow_succ]
    have hpair := (hv.run _ hi (k,b) hk).2.1 ht'
    have htx : B.seen A f t = B.seen A f x :=
      filter_congr fun j hj => hfree j hj t hpair x hx
    have hc : B.pool (insert i A) g t ⊆ (B.pool A f x).filter (fun u => u (B.col i) = b) := by
      intro u hu
      refine mem_filter.mpr ⟨?_,?_⟩
      · unfold pool
        rw [← htx]
        exact sub hu
      · have hi' : i ∈ B.seen (insert i A) g t := by rw [hs',ite_eq_left ht']; simp
        have := (mem_filter.mp hu).2 i hi'
        rw [he] at this
        exact this
    rw [htx,mul_comm _ (2:ℕ),← mul_assoc,mul_comm _ (2:ℕ)]
    exact (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 2 (card_le_card hc)).trans hb)).trans
      (hf.2 x ((hv.pair _ hi k hk).1.1 hx))
  · exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans (hf.2 _ ht)

theorem choices (hv : B.Valid E) : ∃ f, B.Invariant E f := by
  suffices ∀ A ⊆ E, ∃ f, B.Invariant A f from this E (Subset.refl _)
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro ha
    by_cases hn : A.Nonempty
    · obtain ⟨i,hi,hmin⟩ := exists_min_image A (fun j => (B.full j).card) hn
      have hsub := (erase_subset i A).trans ha
      obtain ⟨f,hf⟩ := ih _ (erase_ssubset hi) hsub
      have hg := extend hv i (ha hi) hsub (notMem_erase _ _)
        (fun j hj => hmin j (mem_of_mem_erase hj)) hf
      rw [insert_erase hi] at hg
      exact hg
    · rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨fun _ => (0,false),by simp [Invariant,pool,seen]⟩

theorem simultaneous (hv : B.Valid E) (hf : B.Invariant E f) {t : ℚ} (ht : t ∈ B.times) :
    2^(B.seen E f t).card ≤ B.words.card := by
  have hmem : B.word t ∈ B.pool E f t := by
    refine mem_filter.mpr ⟨mem_image_of_mem _ ht,?_⟩
    intro i hi
    obtain ⟨hi,hit⟩ := mem_filter.mp hi
    exact (hv.run i hi _ (hf.1 i hi)).2.2 _ hit
  exact (Nat.le_mul_of_pos_left _ (card_pos.mpr ⟨_,hmem⟩)).trans (hf.2 t ht)

end Blocks
end
end DSA.Batch.Change
