/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepOrdinaryTape
public import DSA.BoxMachineFill

@[expose] public section

/-!
# Deterministic plan for each ordinary group
-/
namespace DSA.Machine.Tiny.Stacking

open DSA.Box DSA.Box.Ordinary Finset

variable {ι : Type} (X : Instance ι) (tag : ι ↪ ℕ)

def index (A : Finset ι) (B : ℚ) (i : ι) :=
  ⌊rank X tag A (fun _ => 0) i / B⌋₊

def bottom (A : Finset ι) (B : ℚ) (i : ι) :=
  rank X tag A (fun _ => 0) i - (index X tag A B i : ℚ)*B

theorem filled (A : Finset ι) {B ε : ℚ} (hB : 0 < B) (hh : ∀ i ∈ A, X.height i ≤ ε) :
    Filling X A B ε (index X tag A B) (bottom X tag A B) :=
  (rank_spec X tag A (fun _ => 0)).filling hB hh

variable [DecidableEq ι] {X} {τ : ℚ} {J S : Finset ι} {G : Finset (Finset ι)}

def layout (h : Family X τ J S G) (ht : 0 < τ) (hh : ∀ i, X.height i ≤ τ^40) :
    Plan X τ J S G :=
  ⟨h,fun C => index X tag C.val (τ^18),fun C => bottom X tag C.val (τ^18),
    fun C => filled X tag C.val (by positivity) (fun i _ => hh i)⟩

theorem canonical {xs ys : List ι} (h : ys.Sublist xs) (hx : xs.Nodup) :
    (xs.filter fun i => decide (i ∈ ys.toFinset)) = ys := by
  induction h with
  | slnil => rfl
  | @cons ys xs i h ih =>
    obtain ⟨hi,hx⟩ := List.nodup_cons.mp hx
    have hn : i ∉ ys := fun hm => hi (h.subset hm)
    rw [List.filter_cons,ite_eq_right (by simp [hn]),ih hx]
  | @cons_cons ys xs i h ih =>
    obtain ⟨hi,hx⟩ := List.nodup_cons.mp hx
    rw [List.filter_cons,ite_eq_left (by simp)]
    congr 1
    apply Eq.trans _ (ih hx)
    apply List.filter_congr
    intro j hj
    have hne : j ≠ i := fun e => hi (e ▸ hj)
    simp [hne]

theorem hull_eq {xs : List ι} (h : xs ≠ []) :
    Box.endpoints X xs = Box.endpoints X xs.toFinset.toList := by
  let ys := xs.toFinset.toList
  have hn : ys ≠ [] := by simpa [ys]
  have hs (t : ℚ) : (onHulls X).start xs ≤ t ↔ (onHulls X).start ys ≤ t := by
    rw [(endpoints_iff _ h _).1,(endpoints_iff _ hn _).1]
    simp [ys]
  have he (t : ℚ) : t < (onHulls X).stop xs ↔ t < (onHulls X).stop ys := by
    rw [(endpoints_iff _ h _).2,(endpoints_iff _ hn _).2]
    simp [ys]
  exact Prod.ext (le_antisymm ((hs _).mpr le_rfl) ((hs _).mp le_rfl))
    (le_antisymm (le_of_not_gt (fun hl => (lt_irrefl _) ((he _).mp hl)))
      (le_of_not_gt (fun hl => (lt_irrefl _) ((he _).mpr hl))))

variable (P : Plan X τ J S G)

theorem assigned_iff (i : ↥(J \ S)) (b : P.Label) :
    P.assigned i = b ↔ i.val ∈ b.1.val ∧ P.box b.1 i = b.2.val := by
  constructor
  · rintro rfl
    exact ⟨P.mem_owner i,rfl⟩
  · obtain ⟨C,j⟩ := b
    rintro ⟨hi,hj⟩
    change i.val ∈ C.val at hi
    have he := (P.owner_eq i C).mpr hi
    subst C
    exact congrArg (Sigma.mk (P.owner i)) (Subtype.ext hj : (P.assigned i).2 = j)

theorem assigned_surjective : Function.Surjective P.assigned := by
  intro b
  obtain ⟨i,hi,hb⟩ := mem_image.mp b.2.property
  exact ⟨⟨i,P.family.mem b.1.property hi⟩,(assigned_iff P _ b).mpr ⟨hi,hb⟩⟩

end DSA.Machine.Tiny.Stacking
