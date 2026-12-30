/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Coloring
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Restoring long requests with seats

A seat is indexed by height and a color within that height class.
A color remains fixed throughout each lifetime. On entering a child
range, keep unused seats and replace every affected seat with either
a virtual reservation or a new overflow reservation. The proof bounds
the combined use of old seats and new seats for every nonnegative
charge on sources, in particular each individual source indicator.
-/

namespace DSA.Sweep.Seats

open Finset

abbrev Seat := ℚ × ℕ

def rows (f h : ℚ) : Finset Seat :=
  (range ⌊f/h⌋₊).image fun k => (h,k)

def seats (H : Finset ℚ) (f : ℚ) := H.biUnion (rows f)

@[simp] theorem mem_rows {f h : ℚ} {u : Seat} :
    u ∈ rows f h ↔ u.1 = h ∧ u.2 < ⌊f/h⌋₊ := by
  obtain ⟨a, k⟩ := u
  simp [rows, and_comm, eq_comm]

@[simp] theorem mem_seats {H : Finset ℚ} {f : ℚ} {u : Seat} :
    u ∈ seats H f ↔ u.1 ∈ H ∧ u.2 < ⌊f/u.1⌋₊ := by
  simp [seats]

theorem root_width {H : Finset ℚ} {f : ℚ} (hp : ∀ h ∈ H, 0 < h) (hf : 0 ≤ f) :
    (∑ u ∈ seats H f, u.1) + f ≤ (H.card + 1 : ℚ)*f := by
  have hd : (H : Set ℚ).PairwiseDisjoint (rows f) := by
    intro h _ g _ he
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact he ((mem_rows.mp hu).1.symm.trans (mem_rows.mp hv).1)
  rw [seats, sum_biUnion hd, add_mul, one_mul]
  refine add_le_add_left ?_ _
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro h hh
  have hpos := hp h hh
  rw [rows, sum_image (by intro a _ b _ he; exact (Prod.mk.inj he).2)]
  simp only [sum_const, card_range, nsmul_eq_mul]
  exact (le_div_iff₀ hpos).mp (Nat.floor_le (div_nonneg hf hpos.le))

variable {ι δ : Type} (X : Instance ι)

def active (A : Finset ι) (t : ℚ) := A.filter fun i => X.Active i t

structure Coloring (A : Finset ι) (S : Finset Seat) (c : ι → Seat) : Prop where
  valid : ∀ i ∈ A, c i ∈ S
  height : ∀ i ∈ A, (c i).1 = X.height i
  unique : ∀ t, Set.InjOn c ↑(active X A t)

theorem color {A : Finset ι} {H : Finset ℚ} {f : ℚ}
    (hp : ∀ i ∈ A, X.height i ∈ H)
    (ht : ∀ t, ∑ i ∈ active X A t, X.height i ≤ f) :
    ∃ c, Coloring X A (seats H f) c := by
  let B := fun h => A.filter fun i => X.height i = h
  have bound (h t : ℚ) : (active X (B h) t).card ≤ ⌊f/h⌋₊ := by
    by_cases hn : (active X (B h) t).Nonempty
    · obtain ⟨i, hi⟩ := hn
      have hh := (mem_filter.mp (mem_filter.mp hi).1).2
      have hpos : 0 < h := hh ▸ X.pos i
      apply Nat.le_floor
      apply (le_div_iff₀ hpos).mpr
      calc
        _ = ∑ j ∈ active X (B h) t, h := by rw [sum_const, nsmul_eq_mul]
        _ = ∑ j ∈ active X (B h) t, X.height j := by
          exact sum_congr rfl fun j hj => (mem_filter.mp (mem_filter.mp hj).1).2.symm
        _ ≤ _ := le_trans (sum_le_sum_of_subset_of_nonneg
          (filter_subset_filter _ (filter_subset _ A)) (fun j _ _ => (X.pos j).le)) (ht t)
    · simp [not_nonempty_iff_eq_empty.mp hn]
  choose k hk hu using fun h => X.coloring (B h) ⌊f/h⌋₊ (bound h)
  let c := fun i => (X.height i, k (X.height i) i)
  refine ⟨c, fun i hi => mem_seats.mpr ⟨hp i hi, hk _ _ (mem_filter.mpr ⟨hi,rfl⟩)⟩,
    fun _ _ => rfl, ?_⟩
  intro t i hi j hj he
  obtain ⟨hi', hit⟩ := mem_filter.mp hi
  obtain ⟨hj', hjt⟩ := mem_filter.mp hj
  have hh : X.height i = X.height j := (Prod.mk.inj he).1
  by_contra hne
  apply hu (X.height i) i (mem_filter.mpr ⟨hi',rfl⟩) j (mem_filter.mpr ⟨hj',hh.symm⟩)
    hne (X.meet_of_active hit hjt)
  simpa only [hh] using (Prod.mk.inj he).2

def touching (A : Finset ι) (V : Finset ℚ) := A.filter fun i => ∃ t ∈ V, X.Active i t
def covers (V : Finset ℚ) (i : ι) := ∀ t ∈ V, X.Active i t

instance (V : Finset ℚ) (i : ι) : Decidable (covers X V i) := by unfold covers; infer_instance

variable {X} {A : Finset ι} {S : Finset Seat} {c : ι → Seat} {V : Finset ℚ}

theorem Coloring.active_le (hc : Coloring X A S c) (hs : ∀ u ∈ S, 0 ≤ u.1)
    (w : Seat → ℚ) (hw : ∀ u, 0 ≤ w u) (t : ℚ) :
    ∑ i ∈ active X A t, X.height i * w (c i) ≤ ∑ u ∈ S, u.1 * w u := by
  calc
    _ = ∑ u ∈ (active X A t).image c, u.1 * w u := by
      rw [sum_image (hc.unique t)]
      exact sum_congr rfl fun i hi => by rw [hc.height i (mem_filter.mp hi).1]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (image_subset_iff.mpr fun i hi => hc.valid _ (mem_filter.mp hi).1)
      (fun u hu _ => mul_nonneg (hs u hu) (hw u))

/-- Each child receives one replacement per affected seat. The new
source depends on the child and the seat but is independent of the
query slot and of the charge used to test the inequality. -/
theorem Coloring.child (hc : Coloring X A S c) (hs : ∀ u ∈ S, 0 ≤ u.1)
    (V : Finset ℚ) (old : Seat → δ) (virtual : ι → δ) (overflow : δ) :
    ∃ next : Seat → δ,
      (∀ u, next u = old u ∨ next u = overflow ∨
        ∃ i ∈ A, covers X V i ∧ X.height i = u.1 ∧ next u = virtual i) ∧
      ∀ t ∈ V, ∀ w : δ → ℚ, (∀ d, 0 ≤ w d) →
      (∑ i ∈ active X A t, X.height i * w (old (c i))) + (∑ u ∈ S, u.1 * w (next u)) ≤
      (∑ u ∈ S, u.1 * w (old u)) +
      (∑ i ∈ touching X A V, X.height i *
        w (if covers X V i then virtual i else overflow)) := by
  let E := touching X A V
  let repl := fun i => if covers X V i then virtual i else overflow
  have pick (u : Seat) : ∃ d : δ, (u ∉ E.image c → d = old u) ∧
      (u ∈ E.image c → ∃ i ∈ E, c i = u ∧ d = repl i) := by
    by_cases h : u ∈ E.image c
    · obtain ⟨i, hi, he⟩ := mem_image.mp h
      exact ⟨repl i, fun hn => False.elim (hn h), fun _ => ⟨i, hi, he, rfl⟩⟩
    · exact ⟨old u, fun _ => rfl, fun hn => False.elim (h hn)⟩
  choose next hnext using pick
  refine ⟨next, ?_, fun t ht w hw => ?_⟩
  · intro u
    by_cases h : u ∈ E.image c
    · obtain ⟨i, hi, he, hr⟩ := (hnext u).2 h
      have hi' := (mem_filter.mp hi).1
      by_cases cover : covers X V i
      · exact Or.inr (Or.inr ⟨i, hi', cover, (hc.height _ hi').symm.trans (congrArg Prod.fst he),
          by simpa [repl, cover] using hr⟩)
      · exact Or.inr (Or.inl (by simpa [repl, cover] using hr))
    · exact Or.inl ((hnext u).1 h)
  have hsub : E.image c ⊆ S :=
    image_subset_iff.mpr fun i hi => hc.valid _ (mem_filter.mp hi).1
  have hact : active X A t ⊆ E := by
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1, t, ht, (mem_filter.mp hi).2⟩
  have hused : ∑ i ∈ active X A t, X.height i * w (old (c i)) ≤
      ∑ u ∈ E.image c, u.1 * w (old u) := by
    calc
      _ = ∑ u ∈ (active X A t).image c, u.1 * w (old u) := by
        rw [sum_image (hc.unique t)]
        exact sum_congr rfl fun i hi => by rw [hc.height i (mem_filter.mp hi).1]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_mono c hact)
        (fun u hu _ => mul_nonneg (hs _ (hsub hu)) (hw _))
  have hnew : ∑ u ∈ E.image c, u.1 * w (next u) ≤ ∑ i ∈ E, X.height i * w (repl i) := by
    rw [← sum_fiberwise_of_maps_to (g := c) (t := E.image c)
      (fun i hi => mem_image_of_mem c hi) (fun i => X.height i * w (repl i))]
    refine sum_le_sum fun u hu => ?_
    obtain ⟨i, hi, he, hr⟩ := (hnext u).2 hu
    have hh := hc.height _ (mem_filter.mp hi).1
    rw [hr, ← he, hh]
    exact single_le_sum (f := fun i => X.height i * w (repl i))
      (fun j _ => mul_nonneg (X.pos _).le (hw _)) (mem_filter.mpr ⟨hi,rfl⟩)
  have hfree : ∑ u ∈ S \ E.image c, u.1 * w (next u) =
      ∑ u ∈ S \ E.image c, u.1 * w (old u) :=
    sum_congr rfl fun u hu => by rw [(hnext u).1 (mem_sdiff.mp hu).2]
  rw [← sum_sdiff hsub (f := fun u => u.1 * w (next u)),
    ← sum_sdiff hsub (f := fun u => u.1 * w (old u)), hfree]
  unfold repl E at hnew
  linarith

end DSA.Sweep.Seats
