/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.TwoSeatPath

@[expose] public section

/-!
## Moving the boundary of adjacent roles

The short role takes f cells and the tall role yields g cells, with
0 ≤ f ≤ g ≤ 1 in each room. This includes the intermediate frames
where one cell is unused. Only the role being replaced moves.
-/

namespace DSA.Hardness.Two.Frame
open SwapTable (origin base)
open Tests (Bit)

variable {m q k h : ℕ} {a b : Fin 4}

private def transfer (h : ℕ) (ρ : Routing m k) (a b : Fin 4)
    (f g : Fin m → ℕ) : Frame m k where
  home := ρ
  offset i x :=
    if i = a then
      if b < a then origin h a - f x.1 else origin h a
    else if i = b then
      if a < b then origin h b + g x.1 else origin h b
    else origin h i
  height i x := if i = a then h + f x.1 else if i = b then h + (1 - g x.1) else base h i

private theorem tall_height (h : ℕ) (hb : tall b = true) : base h b = h+1 := by
  have hb' : ∀ i, tall i = true → SwapTable.bonus 0 i = 1 := by decide
  exact congrArg (h + ·) (hb' b hb)

private theorem short_height (h : ℕ) (ha : tall a = false) : base h a = h := by
  have ha' : ∀ i, tall i = false → SwapTable.bonus 0 i = 0 := by decide
  exact congrArg (h + ·) (ha' a ha)

private theorem transfer_valid (hh : 3 ≤ h) (ρ : Routing m k)
    (adj : a.val+1 = b.val ∨ b.val+1 = a.val)
    (ha : tall a = false) (hb : tall b = true)
    (f g : Fin m → ℕ) (hf : ∀ x, f x ≤ 1) (hg : ∀ x, g x ≤ 1)
    (fits : ∀ x y, ρ a x = ρ b y → f x.1 ≤ g y.1) :
    (transfer h ρ a b f g).Valid h := by
  have ne : b ≠ a := by omega
  have short := short_height h ha
  have high := tall_height h hb
  have order {i j : Fin 4} (lt : i < j) : origin h i + base h i ≤ origin h j :=
    SwapTable.ordered hh 0 lt
  have top (i : Fin 4) : origin h i + base h i ≤ 4*h+2 := SwapTable.inside hh 0 i
  let T := transfer h ρ a b f g
  have contained (i : Fin 4) (x : Index m k) (e : i ≠ a) :
      origin h i ≤ T.offset i x ∧
        T.offset i x + T.height i x ≤ origin h i + base h i := by
    by_cases ib : i = b
    · subst i
      have := hg x.1
      simp [T, transfer, ne, high]
      split_ifs <;> omega
    · simp [T, transfer, e, ib]
  have ordered (i j : Fin 4) (lt : i < j) (x y : Index m k) (room : ρ i x = ρ j y) :
      T.offset i x + T.height i x ≤ T.offset j y := by
    have old := order lt
    by_cases ia : i = a
    · subst i
      have := hf x.1
      by_cases jb : j = b
      · subst j
        have := fits x y room
        simp [T, transfer, ne, lt, not_lt_of_ge lt.le]
        omega
      · have lower := (contained j y lt.ne').1
        apply le_trans _ lower
        by_cases ba : b < a
        · have := order ba
          simp [T, transfer, ba]
          omega
        · have := order (show a < b by omega)
          have := order (show b < j by omega)
          simp [T, transfer, ba]
          omega
    · have upper := (contained i x ia).2
      by_cases ja : j = a
      · subst j
        have := hf y.1
        by_cases ib : i = b
        · subst i
          have := fits y x room.symm
          have := hg x.1
          simp [T, transfer, ne, lt, not_lt_of_ge lt.le]
          omega
        · by_cases ba : b < a
          · have := order (show i < b by omega)
            have := order ba
            simp only [show T.offset a y = origin h a - f y.1 by simp [T, transfer, ba]]
            omega
          · simpa only [show T.offset a y = origin h a by simp [T, transfer, ba]]
              using upper.trans old
      · exact upper.trans (old.trans (contained j y ja).1)
  constructor
  · intro i x
    by_cases ia : i = a
    · subst i
      have := hf x.1
      by_cases ba : b < a
      · have := order ba
        have := top a
        simp [transfer, ba]
        omega
      · have := order (show a < b by omega)
        have := top b
        simp [transfer, ba]
        omega
    · exact (contained i x ia).2.trans (top i)
  · intro i j ij x y room
    rcases lt_or_gt_of_ne ij with lt | gt
    · exact .inl (ordered i j lt x y room)
    · exact .inr (ordered j i gt y x room.symm)

private theorem lower {ρ : Routing m k} {f g g' : Fin m → ℕ} (ne : b ≠ a)
    (valid : (transfer h ρ a b f g').Valid h) :
    Move q h ⟨b, fun x => 1-g' x, false⟩
      (transfer h ρ a b f g) (transfer h ρ a b f g') := by
  refine ⟨?_, ?_, ?_, valid⟩
  · intro i x
    by_cases e : i = b
    · subst i
      simp [transfer, ne, Change.height]
    · simp [transfer, e]
  · intro i e
    change i ≠ b at e
    refine ⟨rfl, ?_⟩
    funext x
    simp [transfer, e]
  · intro i x y e
    rw [(ρ i).injective e]

private theorem raise {ρ : Routing m k} {f f' g : Fin m → ℕ}
    (valid : (transfer h ρ a b f' g).Valid h) :
    Move q h ⟨a, f', false⟩
      (transfer h ρ a b f g) (transfer h ρ a b f' g) := by
  refine ⟨?_, ?_, ?_, valid⟩
  · intro i x
    by_cases e : i = a <;> simp [transfer, Change.height, e]
  · intro i e
    change i ≠ a at e
    refine ⟨rfl, ?_⟩
    funext x
    simp [transfer, e]
  · intro i x y e
    rw [(ρ i).injective e]

private theorem transfer_zero (h : ℕ) (ρ : Routing m k) (ha : tall a = false)
    (hb : tall b = true) :
    transfer h ρ a b (fun _ => 0) (fun _ => 0) = normal h ρ := by
  unfold normal initial transfer
  congr 1
  · funext i _
    change (if i = a then _ else _) = origin h i
    by_cases ia : i = a
    · subst i
      simp
    · by_cases ib : i = b
      · subst i
        simp [ia]
      · simp [ia, ib]
  · funext i _
    change (if i = a then _ else _) = base h i
    by_cases ia : i = a
    · subst i
      simp [short_height h ha]
    · by_cases ib : i = b
      · subst i
        simp [ia, tall_height h hb]
      · simp [ia, ib]

theorem six_path (hh : 3 ≤ h) (ρ : Routing m k)
    (adj : a.val+1 = b.val ∨ b.val+1 = a.val)
    (ha : tall a = false) (hb : tall b = true) (f g : Bit m)
    (fits : ∀ x y, ρ a x = ρ b y → f.get x.1 ≤ g.get y.1) :
    Path q h (normal h ρ) (six a b f g) (normal h ρ) := by
  have ne : b ≠ a := by omega
  have bound := transfer_valid hh ρ adj ha hb
  let z : Fin m → ℕ := fun _ => 0
  let o : Fin m → ℕ := fun _ => 1
  have hz (x) : z x ≤ 1 := Nat.zero_le _
  have ho (x) : o x ≤ 1 := le_rfl
  have v₁ := bound z g.get hz g.bound (fun _ _ _ => Nat.zero_le _)
  have v₂ := bound f.get g.get f.bound g.bound fits
  have v₃ := bound f.get o f.bound ho (fun x _ _ => f.bound x.1)
  have v₄ := bound o o ho ho (fun _ _ _ => le_rfl)
  have v₅ := bound z o hz ho (fun _ _ _ => Nat.zero_le _)
  have v₆ := bound z z hz hz (fun _ _ _ => le_rfl)
  rw [← transfer_zero h ρ ha hb]
  unfold six
  exact .cons (lower ne v₁) (.cons (raise v₂) (.cons (lower ne v₃)
    (.cons (raise v₄) (.cons (raise v₅) (.cons (lower ne v₆) (.nil _))))))

theorem check_path (hh : 3 ≤ h) (ρ : Routing m k) (a b : Fin 4)
    (adj : a.val+1 = b.val ∨ b.val+1 = a.val) (f g : Bit m)
    (fits : ∀ x y, ρ a x = ρ b y → f.get x.1 ≤ g.get y.1) :
    Path q h (normal h ρ) (Gate.check a b f g).steps (normal h ρ) := by
  have opposite : ∀ i j : Fin 4, i.val+1 = j.val ∨ j.val+1 = i.val →
      tall j = !(tall i) := by decide
  have hb := opposite a b adj
  rw [Gate.steps]
  split
  · rename_i e
    apply six_path hh ρ adj.symm (by simp [hb, e]) e
    intro x y he
    rw [complement_get, complement_get]
    exact Nat.sub_le_sub_left (fits y x he.symm) _
  · rename_i e
    have ha := Bool.eq_false_iff.mpr e
    exact six_path hh ρ adj ha (by simp [hb, ha]) f g fits

end DSA.Hardness.Two.Frame
