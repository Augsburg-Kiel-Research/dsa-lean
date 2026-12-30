/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.TestSeatPath

@[expose] public section

/-!
## Space for one bit comparison

The two adjacent blocks exchange space at their common boundary. The
first role is allowed to grow by at most what the second gives up,
measured separately in each room. This also covers the intermediate
checkpoints at which only the second block has changed.
-/

namespace DSA.Hardness.Tests.Frame

variable {m q U : ℕ}

def transfer (U : ℕ) (ρ : Map m) (a b : Fin 4) (f g : Fin m → ℕ) : Frame m where
  home := ρ
  offset i x :=
    if i = a then
      if b.val < a.val then i.val*U - f x else i.val*U
    else if i = b then
      if a.val < b.val then i.val*U + g x else i.val*U
    else i.val*U
  height i x := if i = a then U + f x else if i = b then U - g x else U

private theorem two_blocks {i j : ℕ} (h : i+1 < j) : i*U+U+U ≤ j*U := by
  rw [← Nat.succ_mul]
  exact block_le h

private theorem transfer_valid (ρ : Map m) (a b : Fin 4)
    (adj : a.val+1 = b.val ∨ b.val+1 = a.val)
    (f g : Fin m → ℕ) (hf : ∀ x, f x ≤ U) (hg : ∀ x, g x ≤ U)
    (fits : ∀ x y, ρ a x = ρ b y → f x ≤ g y) :
    (transfer U ρ a b f g).Valid U := by
  have ha : b ≠ a := by omega
  have lower : b.val < a.val → U ≤ a.val*U := by
    intro h
    have := block_le (U:=U) h
    omega
  have upper : a.val < b.val → a.val*U+U+U ≤ 4*U :=
    fun h => two_blocks (by omega)
  let T := transfer U ρ a b f g
  have ordered (i j : Fin 4) (h : i < j) (x y : Fin m) (room : ρ i x = ρ j y) :
      T.offset i x + T.height i x ≤ T.offset j y := by
    have h₀ := block_le (U:=U) (show i.val < j.val from h)
    have h₁ := hf x
    have h₂ := hf y
    have h₃ := hg x
    by_cases hi : i = a
    · subst i
      by_cases jb : j = b
      · subst j
        have := fits x y room
        have hab : a.val < b.val := h
        simp [T, transfer, ha, hab, not_lt_of_ge hab.le]
        omega
      · have ja : j ≠ a := by omega
        simp [T, transfer, ja, jb]
        split
        · omega
        · have := two_blocks (U:=U) (i:=a.val) (j:=j.val) (by omega)
          omega
    · by_cases hj : j = a
      · subst j
        by_cases ib : i = b
        · subst i
          have := fits y x room.symm
          have hba : b.val < a.val := h
          simp [T, transfer, ha, hba, not_lt_of_ge hba.le]
          omega
        · simp [T, transfer, hi, ib]
          split
          · have := two_blocks (U:=U) (i:=i.val) (j:=a.val) (by omega)
            omega
          · omega
      · simp only [T, transfer, ite_eq_right hi, ite_eq_right hj]
        split_ifs <;> omega
  constructor
  · intro i x
    have h₀ := block_le (U:=U) i.isLt
    have h₁ := hf x
    have h₂ := hg x
    by_cases hi : i = a
    · subst i
      simp [transfer]
      split <;> omega
    · simp only [transfer, ite_eq_right hi]
      split_ifs <;> omega
  · intro i j h x y room
    rcases lt_or_gt_of_ne h with h | h
    · exact .inl (ordered i j h x y room)
    · exact .inr (ordered j i h y x room.symm)

private theorem fixed_move {F G : Frame m} {s : Act m}
    (he : G.home = F.home) (valid : G.Valid U)
    (ht : ∀ i x, G.height i x = if i = s.role then s.height U x else F.height i x)
    (ho : ∀ i, i ≠ s.role → G.offset i = F.offset i) : Move q U s F G := by
  refine ⟨ht, fun i hi => ⟨congrFun he i, ho i hi⟩, ?_, valid⟩
  intro i x y h
  rw [he] at h
  rw [(F.home i).injective h]

/-- The four transitions with their intermediate placements exposed. -/
theorem test_moves (hu : 6 ≤ U) (ρ : Map m) (a b : Fin 4)
    (adj : a.val+1 = b.val ∨ b.val+1 = a.val) (f g : Bit m)
    (fits : ∀ x y, ρ a x = ρ b y → f.get x ≤ g.get y) :
    let D := transfer U ρ a b (fun _ => 0) g.get
    let T := transfer U ρ a b f.get g.get
    Move q U ⟨b,.lower g⟩ (normal U ρ) D ∧ Move q U ⟨a,.raise f⟩ D T ∧
      Move q U ⟨a,.normal⟩ T D ∧ Move q U ⟨b,.normal⟩ D (normal U ρ) := by
  have hba : b ≠ a := by omega
  have hf (x) : f.get x ≤ U := (f.bound x).trans (by omega)
  have hg (x) : g.get x ≤ U := (g.bound x).trans (by omega)
  let D := transfer U ρ a b (fun _ => 0) g.get
  let T := transfer U ρ a b f.get g.get
  have d : D.Valid U := transfer_valid ρ a b adj _ _ (fun _ => Nat.zero_le _) hg
    (fun _ _ _ => Nat.zero_le _)
  have t : T.Valid U := transfer_valid ρ a b adj _ _ hf hg fits
  change Move q U ⟨b,.lower g⟩ (normal U ρ) D ∧ Move q U ⟨a,.raise f⟩ D T ∧
    Move q U ⟨a,.normal⟩ T D ∧ Move q U ⟨b,.normal⟩ D (normal U ρ)
  refine ⟨?_,?_,?_,?_⟩
  · refine fixed_move (F:=normal U ρ) rfl d ?_ ?_
    · intro i x
      by_cases e : i = b
      · subst i
        simp [D, transfer, Act.height, hba]
      · simp [D, transfer, normal, e]
    · intro i hi
      change i ≠ b at hi
      funext x
      simp [D, transfer, normal, hi]
  · refine fixed_move (F:=D) rfl t ?_ ?_
    · intro i x
      by_cases e : i = a <;> simp [D, T, transfer, Act.height, e]
    · intro i hi
      change i ≠ a at hi
      funext x
      simp [D, T, transfer, hi]
  · refine fixed_move (F:=T) rfl d ?_ ?_
    · intro i x
      by_cases e : i = a <;> simp [D, T, transfer, Act.height, e]
    · intro i hi
      change i ≠ a at hi
      funext x
      simp [D, T, transfer, hi]
  · refine fixed_move (F:=D) rfl (normal_valid U ρ) ?_ ?_
    · intro i x
      by_cases e : i = b <;> simp [D, transfer, normal, Act.height, e]
    · intro i hi
      change i ≠ b at hi
      funext x
      simp [D, transfer, normal, hi]

theorem test_path (hu : 6 ≤ U) (ρ : Map m) (a b : Fin 4)
    (adj : a.val+1 = b.val ∨ b.val+1 = a.val) (f g : Bit m)
    (fits : ∀ x y, ρ a x = ρ b y → f.get x ≤ g.get y) :
    Path q U (normal U ρ) (test a b f g) (normal U ρ) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := test_moves (q := q) hu ρ a b adj f g fits
  exact .cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ (.nil _))))

end DSA.Hardness.Tests.Frame
