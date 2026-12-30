/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Address

@[expose] public section

/-!
# Sweep layout for the finite choices

The bijections in this file let the comparison use typed locations and
the sweep use numerical indices. Their choice does not affect correctness.
-/
namespace DSA.Address
open Parameters Sweep

variable {ι : Type} {D : ℕ}

noncomputable def code (x : Choice D) : ℕ := (option D x).val
def cap (D : ℕ) := Fintype.card (Choice D) - 1

noncomputable def decode (D k : ℕ) : Choice D :=
  if h : k < Fintype.card (Choice D) then (option D).symm ⟨k,h⟩ else .inl none

theorem code_le (x : Choice D) : code x ≤ cap D := Nat.le_pred_of_lt (option D x).isLt

@[simp] theorem decode_code (x : Choice D) : decode D (code x) = x := by
  rw [decode,code,dite_eq_left (option D x).isLt]
  exact (option D).symm_apply_apply _

noncomputable def place : Choice D → Placement (Fintype.card (Shared D))
  | .inl c => .shared (number D c)
  | .inr u => .fixed (span (D := D) (.inr u))

theorem dest_iff (x : Choice D) (i : Fin (Fintype.card (Shared D))) :
    (place x).dest = some i ↔ x = shared D i := by
  cases x with
  | inl c =>
    change some (number D c) = some i ↔ Sum.inl c = Sum.inl ((number D).symm i)
    rw [Option.some.injEq,Sum.inl.injEq,Equiv.eq_symm_apply]
  | inr u =>
    exact iff_of_false (by simp [place,Placement.dest]) (by simp [shared])

noncomputable def layout (hd : 1024 ≤ D) (Y : Instance ι) :
    Layout ι (Fintype.card (Shared D)) where
  height := height D
  height_nonneg := (main_pos D).le.trans (height_ge D)
  cells d := interval ((number D).symm d)
  budget d := budget ((number D).symm d)
  budget_nonneg _ := budget_nonneg hd _
  choice _ k := place (decode D k)
  eligible i k := decide (legal (Y.height i) (decode D k))

variable (hd : 1024 ≤ D) (Y : Instance ι)

theorem layout_span (i : ι) (k : ℕ) : (layout hd Y).span i k = span (decode D k) := by
  simp only [Layout.span,layout]
  cases decode D k with
  | inl c => simp [place,span]
  | inr u => rfl

theorem layout_legal (i : ι) (k : ℕ) :
    (layout hd Y).Legal Y i k ↔ legal (Y.height i) (decode D k) := by
  rw [Layout.Legal,layout_span]
  refine ⟨fun h => of_decide_eq_true h.1,fun h => ⟨decide_eq_true h,
    (bounds hd _).1,enough hd (Y.pos i) h,(bounds hd _).2⟩⟩

theorem layout_ok {i j : ι} {k l : ℕ} (h : ok (decode D k) (decode D l)) :
    (layout hd Y).Compatible i k j l := by
  rw [Layout.Compatible,layout_span,layout_span]
  rcases h with h | h | ⟨c,hk,hl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨number D c,?_,?_⟩) <;>
      simp only [layout,hk,hl,place,Placement.dest]

theorem layout_small (i : ι) (k : ℕ) (d : Fin (Fintype.card (Shared D)))
    (h : (layout hd Y).Legal Y i k) (hm : ((layout hd Y).choice i k).dest = some d) :
    Y.height i ≤ Box.rho (error D) * (layout hd Y).budget d := by
  have he := (layout_legal hd Y i k).mp h
  rw [(dest_iff _ _).mp hm] at he
  exact shared_small hd he

theorem admissible [Fintype ι] (g : ι → Choice D)
    (eligible : ∀ i, legal (Y.height i) (g i))
    (compatible : ∀ i j, i ≠ j → Y.Meet i j → ok (g i) (g j))
    (limits : ∀ t (c : Shared D),
      ∑ i ∈ Y.live t, (if g i = .inl c then Y.height i else 0) ≤ budget c) :
    (layout hd Y).Admissible Y (cap D) (fun i => code (g i)) := by
  constructor
  · intro i
    refine ⟨code_le _,(layout_legal hd Y _ _).mpr ?_⟩
    rw [decode_code]
    exact eligible i
  · intro i j hne hm
    apply layout_ok
    rw [decode_code,decode_code]
    exact compatible i j hne hm
  · intro t d
    simp only [layout,decode_code,dest_iff]
    exact limits t ((number D).symm d)

noncomputable def trial {n : ℕ} (Z : Instance (Fin n)) (owner : ι → Fin n)
    (offset : ι → ℚ) (pack : Finset (Fin n) → ℚ → Fin n → ℚ)
    (hd : 1024 ≤ D) : Sweep.Trial ι :=
  ⟨n,Fintype.card (Shared D),cap D,Z,layout hd Z,owner,offset,pack⟩

theorem ready {n : ℕ} {ε H : ℚ} (hD : 1024 ≤ Sweep.D ε) (X : Instance ι)
    (Z : Instance (Fin n)) {owner : ι → Fin n} {offset : ι → ℚ}
    {pack : Finset (Fin n) → ℚ → Fin n → ℚ}
    (hex : Expansion X Z (Sweep.Trial.factor ε (error (Sweep.D ε)) (tau (Sweep.D ε)) H)
      owner offset)
    (hs : SmallPack Z (error (Sweep.D ε)) (Box.rho (error (Sweep.D ε))) pack) :
    (trial Z owner offset pack hD).Ready X ε (error (Sweep.D ε)) (tau (Sweep.D ε))
      (Box.rho (error (Sweep.D ε))) H := by
  refine ⟨hex,hs,fun i k d _ => layout_small hD Z i k d,fun d => (space _).le,?_⟩
  change height (Sweep.D ε) ≤ _
  simp [height,overflow,theta,div_eq_mul_inv]

end DSA.Address
