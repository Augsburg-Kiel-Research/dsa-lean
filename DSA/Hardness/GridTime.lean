/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ThreeArrayTour

@[expose] public section

/-!
## The square array with a general middle interval

The middle calendar begins with one request per block. Each of these
requests is issued at its own row event, keeping its departure in the
middle unchanged. The last row event is slot zero of the middle, so no
extra copy of the initial requests is required.
-/

namespace DSA.Hardness.Grid

abbrev Row := Three.Array.Row
abbrev Cell := Three.Array.Cell
abbrev Block := Three.Array.Block
abbrev Long := Three.Array.Long

export Three.Array (corner noncorner block_card cell_card long_card)

abbrev Job (u : ℕ) (I : Type) := Block u ⊕ Cell u ⊕ I ⊕ Cell u ⊕ Long u ⊕ Bool

variable {u a : ℕ} {I : Type} {S : Prefix I}

def initial (b : Block u) : Job u I := .inl b
def wall (c : Cell u) : Job u I := .inr (.inl c)
def test (i : I) : Job u I := .inr (.inr (.inl i))
def late (c : Cell u) : Job u I := .inr (.inr (.inr (.inl c)))
def final (b : Long u) : Job u I := .inr (.inr (.inr (.inr (.inl b))))
def edge (k : Bool) : Job u I := .inr (.inr (.inr (.inr (.inr k))))

structure Middle (u a : ℕ) {I : Type} (S : Prefix I) where
  parent : Block u ≃ {i : I // S.start i = 0}
  size : ∀ b, S.height (parent b).val = 2*a

def afterTests (u : ℕ) (S : Prefix I) := 2*u + (S.T+1)

def issue (P : Middle u a S) (i : I) :=
  if h : S.start i = 0 then (P.parent.symm ⟨i,h⟩).1.val+1 else 2*u+S.start i

theorem issue_parent (P : Middle u a S) (b : Block u) :
    issue P (P.parent b).val = b.1.val+1 := by
  simp [issue, (P.parent b).property]

theorem issue_le (P : Middle u a S) (i : I) :
    issue P i ≤ 2*u + S.start i := by
  unfold issue
  split
  · have := (P.parent.symm ⟨i,by assumption⟩).1.isLt
    omega
  · exact le_rfl

theorem issue_lt (P : Middle u a S) (i : I) (t : ℕ) (ht : 0 < t) :
    issue P i < 2*u+t ↔ S.start i < t := by
  by_cases h : S.start i = 0
  · have := issue_le P i
    omega
  · simp [issue,h]

def start (P : Middle u a S) : Job u I → ℕ
  | .inl _ => 0
  | .inr (.inl c) => c.1.val+1
  | .inr (.inr (.inl i)) => issue P i
  | .inr (.inr (.inr (.inl _))) => afterTests u S
  | .inr (.inr (.inr (.inr (.inl b)))) => afterTests u S + b.val.1.val+1
  | .inr (.inr (.inr (.inr (.inr _)))) => afterTests u S + 1

def stop (u : ℕ) (S : Prefix I) : Job u I → ℕ
  | .inl b => b.1.val+1
  | .inr (.inl c) => afterTests u S + c.2.val+1
  | .inr (.inr (.inl i)) => 2*u + S.stop i
  | .inr (.inr (.inr (.inl c))) => afterTests u S + c.2.val+1
  | .inr (.inr (.inr (.inr _))) => afterTests u S + 2*u+1

def height (a : ℕ) (S : Prefix I) : Job u I → ℕ
  | .inl _ => 4*a
  | .inr (.inl _) => a
  | .inr (.inr (.inl i)) => S.height i
  | .inr (.inr (.inr (.inl _))) => a
  | .inr (.inr (.inr (.inr (.inl _)))) => 4*a
  | .inr (.inr (.inr (.inr (.inr _)))) => 2*a

def tape (hu : 0 < u) (ha : 0 < a) (P : Middle u a S) : Prefix (Job u I) where
  T := afterTests u S + 2*u
  start := start P
  stop := stop u S
  height := height a S
  red := Sum.elim (fun _ => false) (Sum.elim (fun _ => false) (Sum.elim S.red (fun _ => false)))
  valid := by
    rintro (b | c | i | c | f | k)
    · exact Nat.zero_lt_succ _
    · simp only [start, stop, afterTests]; omega
    · exact (issue_le P i).trans_lt (Nat.add_lt_add_left (S.valid i) _)
    · simp only [start, stop]; omega
    · simp only [start, stop]; omega
    · simp only [start, stop]; omega
  pos := by
    rintro (b | c | i | c | f | k)
    · exact Nat.mul_pos (by decide : 0 < 4) ha
    · exact ha
    · exact S.pos i
    · exact ha
    · exact Nat.mul_pos (by decide : 0 < 4) ha
    · exact Nat.mul_pos (by decide : 0 < 2) ha
  endBy := by
    rintro (b | c | i | c | f | k)
    · simp only [stop]; omega
    · simp only [stop]; omega
    · have := S.endBy i
      simp only [stop, afterTests]; omega
    · simp only [stop]; omega
    · exact le_rfl
    · exact le_rfl

variable (hu : 0 < u) (ha : 0 < a) (P : Middle u a S)

theorem slots : (tape hu ha P).T+1 = S.T+1 + 4*u+1 := by
  change afterTests u S + 2*u + 1 = _
  unfold afterTests
  omega

theorem initial_active (b : Block u) (t : ℕ) :
    (tape hu ha P).Active (initial b) t ↔ t ≤ b.1.val := by
  change (0 ≤ t ∧ t < b.1.val+1) ↔ _
  omega

theorem wall_active (c : Cell u) (t : ℕ) :
    (tape hu ha P).Active (wall c) t ↔ c.1.val < t ∧ t ≤ afterTests u S + c.2.val := by
  change (c.1.val+1 ≤ t ∧ t < afterTests u S + c.2.val+1) ↔ _
  omega

theorem parent_active (b : Block u) (t : ℕ) (ht : t ≤ 2*u) :
    (tape hu ha P).Active (test (P.parent b).val) t ↔ b.1.val < t := by
  change (issue P (P.parent b).val ≤ t ∧ t < 2*u + S.stop (P.parent b).val) ↔ _
  rw [issue_parent]
  have := S.valid (P.parent b).val
  omega

theorem early_test (i : I) (t : ℕ) (ht : t ≤ 2*u)
    (h : (tape hu ha P).Active (test i) t) : S.start i = 0 := by
  by_contra e
  have bound : issue P i ≤ t := h.1
  simp [issue,e] at bound
  omega

theorem test_active (i : I) (t : ℕ) :
    (tape hu ha P).Active (test i) (2*u+t) ↔ S.Active i t := by
  change (issue P i ≤ 2*u+t ∧ 2*u+t < 2*u+S.stop i) ↔ (S.start i ≤ t ∧ t < S.stop i)
  have := issue_lt P i (t+1) (by omega)
  omega

theorem test_meet (i j : I) :
    (tape hu ha P).input.Meet (test i) (test j) ↔ S.input.Meet i j := by
  simp only [Prefix.input, Instance.Meet, Nat.cast_lt, tape, test, start, stop,
    issue_lt P i _ (Nat.zero_lt_of_lt (S.valid j)), issue_lt P j _ (Nat.zero_lt_of_lt (S.valid i))]

theorem late_active (c : Cell u) (t : ℕ) :
    (tape hu ha P).Active (late c) t ↔
      afterTests u S ≤ t ∧ t ≤ afterTests u S+c.2.val := by
  change (afterTests u S ≤ t ∧ t < afterTests u S+c.2.val+1) ↔ _
  omega

theorem final_active (b : Long u) (t : ℕ) :
    (tape hu ha P).Active (final b) t ↔
      afterTests u S+b.val.1.val < t ∧ t ≤ afterTests u S+2*u := by
  change (afterTests u S+b.val.1.val+1 ≤ t ∧ t < afterTests u S+2*u+1) ↔ _
  omega

theorem edge_active (k : Bool) (t : ℕ) :
    (tape hu ha P).Active (edge k) t ↔
      afterTests u S < t ∧ t ≤ afterTests u S+2*u := by
  change (afterTests u S+1 ≤ t ∧ t < afterTests u S+2*u+1) ↔ _
  omega

theorem wall_test (c : Cell u) (t : ℕ) (ht : t ≤ S.T) :
    (tape hu ha P).Active (wall c) (2*u+t) := by
  rw [wall_active]
  unfold afterTests
  omega

theorem active_test_slot (t : ℕ) (ht : t ≤ S.T) (j : Job u I) :
    (tape hu ha P).Active j (2*u+t) ↔
      (∃ c, j = wall c) ∨ ∃ i, j = test i ∧ S.Active i t := by
  have early : 2*u+t < afterTests u S := by unfold afterTests; omega
  rcases j with b | c | i | c | f | k
  · rw [show Sum.inl b = (initial b : Job u I) from rfl,initial_active]
    simp [initial, wall, test]
    omega
  · exact iff_of_true (wall_test hu ha P c t ht) (.inl ⟨c,rfl⟩)
  · change (tape hu ha P).Active (test i) _ ↔ _
    rw [test_active]
    simp [wall,test]
  · change (tape hu ha P).Active (late c) _ ↔ _
    rw [late_active]
    simp [wall,test]
    omega
  · change (tape hu ha P).Active (final f) _ ↔ _
    rw [final_active]
    simp [wall,test]
    omega
  · change (tape hu ha P).Active (edge k) _ ↔ _
    rw [edge_active]
    simp [wall,test]
    omega

end DSA.Hardness.Grid
