/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.UnitRAMLayers

@[expose] public section

/-!
# Grouping with explicit addresses

Each nonempty output box lists its members and their row numbers.
A new ordinary box uses consecutive rows. The auxiliary rows already
carry numbers, so their residues give the desired offsets directly.
-/
namespace DSA.Box.Fast
open Finset Algorithm
variable {ι : Type} {X : Instance ι} {b s m n d R : ℕ} {u : ℚ} {ms : List ℚ}
    {xs ys zs : List ι}
variable [DecidableEq ι] {A : Finset ι} {c : ι → ℕ}

abbrev Located (ι : Type) := List (List (ι × ℕ))

def bundle (xs : List ι) (row : ι → ℕ) := xs.map fun i => (i,row i)
def groups (ps : Located ι) := ps.map (List.map Prod.fst)

def placements (b : ℕ) (c : ι → ℕ) (aux ordinary : List (List ι)) : Located ι :=
  aux.map (fun l => bundle l (fun i => c i % b)) ++
    ordinary.map (fun l => bundle l (fun i => l.idxOf i))

def LocatedCorrect (X : Instance ι) (b : ℕ) (ps : Located ι) :=
  ∀ l ∈ ps, (∀ a ∈ l, a.2 < b) ∧
    ∀ a ∈ l, ∀ e ∈ l, a.1 ≠ e.1 → X.Meet a.1 e.1 → a.2 ≠ e.2

theorem groups_eq (b : ℕ) (c : ι → ℕ) (aux ordinary : List (List ι)) :
    groups (placements b c aux ordinary) = aux ++ ordinary := by
  simp [groups,placements,bundle,Function.comp_def]

omit [DecidableEq ι] in
theorem bundle_correct {f : ι → ℕ} (h : ∀ i ∈ xs, f i < b)
    (hs : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → X.Meet i j → f i ≠ f j) :
    (∀ a ∈ bundle xs f, a.2 < b) ∧
    ∀ a ∈ bundle xs f, ∀ e ∈ bundle xs f, a.1 ≠ e.1 → X.Meet a.1 e.1 → a.2 ≠ e.2 := by
  constructor
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact h _ hi
  · intro a ha e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    exact hs i hi j hj

theorem placements_correct {aux ordinary : List (List ι)}
    (hb : 0 < b) (ha : Bands X b c xs aux) (hband : SingleBand b c aux)
    (hc : Low X R xs.toFinset c) (hs : Sized b ordinary) :
    LocatedCorrect X b (placements b c aux ordinary) := by
  intro l hl
  rcases List.mem_append.mp hl with hl|hl
  · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hl
    have hm (i : ι) (hi : i ∈ g) : i ∈ xs.toFinset :=
      List.mem_toFinset.mpr (ha.perm.mem_iff.mp (List.mem_flatten.mpr ⟨g,hg,hi⟩))
    apply bundle_correct (fun _ _ => Nat.mod_lt _ hb)
    exact fun i hi j hj hij h => distinct (hband g hg i hi j hj)
      (hc.proper i (hm _ hi) j (hm _ hj) hij h)
  · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hl
    apply bundle_correct (fun _ hi => (List.idxOf_lt_length_iff.mpr hi).trans_le (hs g hg).2)
    exact fun _ hi _ _ hij _ he => hij ((List.idxOf_inj hi).mp he)

def rowCount (b s n : ℕ) := width b s n + 3*budget (b*s*s)

def unit (X : Instance ι) (b s : ℕ) (xs : List ι) :=
  let v := (assign X b s xs).out
  let aux := auxiliary X b v.2 (rowCount b s xs.length) v.1.residual
  placements b v.2 aux v.1.ordinary

theorem unit_spec (X : Instance ι) (hb : 0 < b) (hs : 0 < s) (xs : List ι) :
    UnitBoxes X b s xs (groups (unit X b s xs)) ∧ LocatedCorrect X b (unit X b s xs) := by
  let g := (assign X b s xs).out.1
  let c := (assign X b s xs).out.2
  obtain ⟨⟨hg,hc,_⟩,hr,_,_⟩ := assign_spec X hb hs xs
  have hc' : Low X (budget (b*s*s)) g.residual.toFinset c := by simpa [g,c] using hc
  let aux := auxiliary X b c (rowCount b s xs.length) g.residual
  have hn : ∀ i ∈ g.residual, c i < rowCount b s xs.length :=
    fun i hi => hr i (mem_union_right _ (List.mem_toFinset.mpr hi))
  obtain ⟨ha,hband,hload⟩ := auxiliary_spec hc' hb hn
  change UnitBoxes X b s xs (groups (placements b c aux g.ordinary)) ∧ _
  rw [groups_eq]
  refine ⟨⟨?_,?_,?_⟩,placements_correct hb ha hband hc' hg.sized⟩
  · rw [List.flatten_append]
    exact (ha.perm.append_right _).trans hg.perm
  · intro ys hy
    exact (List.mem_append.mp hy).elim (ha.room ys) (fun h => short_room X (hg.sized ys h))
  · intro t
    have he : committed X b t (aux ++ g.ordinary) =
        committed X b t aux + committed X b t g.ordinary := by
      simp only [committed,units_append,Nat.mul_add]
    rw [he]
    have h₁ := hg.load t
    have h₂ := Nat.mul_le_mul_left s (hload t)
    unfold loss
    simp only [Nat.mul_add] at h₁ h₂ ⊢
    dsimp only [aux,g,c] at h₁ h₂ ⊢
    omega

end DSA.Box.Fast
