/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeCosts

@[expose] public section

/-!
# Counting spatial words by thresholds

An active vertex carries a nondecreasing rank whose parity gives its
class. The maximum rank through a mixed column strictly increases.
Consequently replacing its parity arbitrarily can be realized by
decreasing that rank by at most one. The resulting spatial word still
comes from nondecreasing ranks.
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {X : Instance ι} {y : ι → ℝ} {S A : Finset ι}
    {w v : ι → ι → ℝ} {B H : ℝ} {i j : ι}

variable {s b : ℕ}

def encode (b : ℕ) (f : Fin s → ℕ) (k : Fin (b+1)) : Fin (s+1) :=
  ⟨(univ.filter fun i => f i ≤ k.val).card,
    Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin _))⟩

theorem encode_eq {f g : Fin s → ℕ} (hm : Monotone f) (hn : Monotone g)
    (hf : ∀ i, f i ≤ b+1) (hg : ∀ i, g i ≤ b+1)
    (he : encode b f = encode b g) : f = g := by
  have cmp (u v : Fin s → ℕ) (hu : Monotone u) (hv : Monotone v)
      (h : ∀ i, v i ≤ b+1) (hc : encode b u = encode b v) (i : Fin s) : v i ≤ u i := by
    by_contra! hlt
    let k : Fin (b+1) := ⟨u i,hlt.trans_le (h i)⟩
    have hh := congrArg Fin.val (congrFun hc k)
    have hsub : (univ.filter fun j => v j ≤ u i) ⊂ (univ.filter fun j => u j ≤ u i) := by
      constructor
      · intro j hj
        have hji : j ≤ i := le_of_not_gt fun h => hlt.not_ge
          ((hv h.le).trans (mem_filter.mp hj).2)
        exact mem_filter.mpr ⟨mem_univ _,hu hji⟩
      · exact fun h => hlt.not_ge (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ i,le_rfl⟩))).2
    exact (card_lt_card hsub).ne hh.symm
  exact funext fun i => le_antisymm (cmp g f hn hm hf he.symm i) (cmp f g hm hn hg he i)

theorem words_bound (T : Table s)
    (h : ∀ t ∈ T.times, ∃ f : Fin s → ℕ, Monotone f ∧ (∀ i, f i ≤ b+1) ∧
      ∀ i, paint (f i) = paint (T.rank i t)) :
    T.schedule.words.card ≤ (s+1)^(b+1) := by
  let W := T.schedule.words
  have exists_code (a : ↥W) : ∃ f : Fin s → ℕ, Monotone f ∧ (∀ i, f i ≤ b+1) ∧
      ∀ i, paint (f i) = a.val i := by
    obtain ⟨t,ht,he⟩ := mem_image.mp a.property
    rw [← he]
    exact h t ht
  choose f hm hf hc using exists_code
  have inj : Function.Injective fun a : ↥W => encode b (f a) := by
    intro a d he
    have hh := encode_eq (hm a) (hm d) (hf a) (hf d) he
    exact Subtype.ext (funext fun i => (hc a i).symm.trans (hh.symm ▸ hc d i))
  have := Fintype.card_le_of_injective _ inj
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using this

structure Palette (S A : Finset ι) (y : ι → ℝ) (b : ℕ) where
  rank : ι → ℕ
  bound : ∀ i ∈ A, rank i ≤ b+1
  mono : ∀ i ∈ A, ∀ j ∈ A, y i ≤ y j → rank i ≤ rank j
  color : ∀ i ∈ A, paint (rank i) = bit S i

def adjust (n : ℕ) (c : Bool) := if paint n = c then n else n+1

theorem adjust_color (n : ℕ) (c : Bool) : paint (adjust n c) = c := by
  unfold adjust
  split
  · assumption
  rename_i h
  rw [paint_succ]
  cases h₁ : paint n <;> cases h₂ : c <;> simp_all only [Bool.not_false,Bool.not_true,not_true_eq_false]

theorem adjust_bound (n : ℕ) (c : Bool) : n ≤ adjust n c ∧ adjust n c ≤ n+1 := by
  unfold adjust
  split <;> omega

theorem palette (hy : X.Fits y H) {t : ℚ} (ha : ∀ i ∈ A, X.Active i t)
    (hp : Budget X y A (change S) b) : Nonempty (Palette S A y b) := by
  let p := hp.potential
  let n (i : ι) := ⌊p.z i⌋₊
  refine ⟨⟨fun i => adjust (n i) (bit S i),?_,?_,fun i _ => adjust_color _ _⟩⟩
  · intro i hi
    have hn : n i ≤ b := by
      have hh := (Nat.floor_le (p.bound _ hi).1).trans (p.bound _ hi).2
      exact_mod_cast hh
    exact (adjust_bound _ _).2.trans (Nat.succ_le_succ hn)
  · intro i hi j hj hij
    by_cases he : i = j
    · subst j; exact le_rfl
    have hm := X.meet_of_active (ha _ hi) (ha _ hj)
    have ht : y i < y j := by
      rcases hy.sep _ _ he hm with h|h <;> linarith [X.height_pos i,X.height_pos j]
    have h := p.arc i hi j hj ⟨hm,ht⟩
    have hn : n i ≤ n j :=
      Nat.floor_mono ((le_add_of_nonneg_right (change_nonneg _ _ _)).trans h)
    rcases hn.eq_or_lt with hn | hn
    · have he' : bit S i = bit S j := by
        by_contra hne
        rw [change,ite_eq_right hne] at h
        have hh : ((n i : ℝ)+1) ≤ p.z j :=
          (add_le_add_left (Nat.floor_le (p.bound _ hi).1) _).trans h
        rw [hn] at hh
        exact (Nat.lt_floor_add_one (p.z j)).not_ge hh
      rw [hn,he']
    · exact (adjust_bound _ _).2.trans (hn.trans_le (adjust_bound _ _).1)

end
end DSA.Batch.Change
