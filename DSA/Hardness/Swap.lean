/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std

@[expose] public section

/-!
## Tests with two consecutive heights

A short request has height h and a tall one h+1. A room has width
4h+2. Before and after a comparison each of the two pairs contributes
one short and one tall request. The lemmas apply to both h=3 and h=5.
-/

namespace DSA.Hardness.Swap

variable {h n s t w : Nat}

/-- Five short requests exceed the room capacity. -/
theorem capacity (hh : 3 ≤ h) (space : n*h ≤ 4*h+2) : n ≤ 4 := by
  apply Classical.byContradiction
  intro hn
  have := Nat.mul_le_mul_right h (show 5 ≤ n by omega)
  omega

/-- A full room has two short and two tall requests. -/
theorem fullRoom (hh : 3 ≤ h) (load : h*s+(h+1)*t = 4*h+2) : s = 2 ∧ t = 2 := by
  have he : (s+t)*h + t = 4*h+2 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm h s, Nat.mul_comm h t] at load
    rw [Nat.add_mul]
    omega
  have hu := capacity (n := s+t) hh (by omega)
  have hl : 4 ≤ s+t := by
    apply Classical.byContradiction
    intro hn
    have := Nat.mul_le_mul_right h (show s+t ≤ 3 by omega)
    omega
  rw [show s+t = 4 by omega] at he
  omega

/-- At a full checkpoint the two unchanged roles use 2h+1. The other
two roles have n requests between them, of which t are tall. -/
theorem fullPair (hh : 3 ≤ h) (ht : t ≤ n) (load : n*h+t = 2*h+1) :
    n = 2 ∧ t = 1 := by
  have hu : n ≤ 2 := by
    apply Classical.byContradiction
    intro hn
    have := Nat.mul_le_mul_right h (show 3 ≤ n by omega)
    omega
  have hl : 2 ≤ n := by
    apply Classical.byContradiction
    intro hn
    have := Nat.mul_le_mul_right h (show n ≤ 1 by omega)
    omega
  rw [show n = 2 by omega] at load
  omega

/-- At step 2 the short role A has α tall requests and E has e₁−ζ.
At step 4 A is tall and E is short. The spaces at steps 1 and 3
are measured using only the minimum height. -/
theorem four_changes {e₁ a₁ e₂ a₂ α ζ : Nat} (hh : 3 ≤ h)
    (ha : α ≤ a₁) (he : ζ ≤ e₁)
    (one : (3+e₁)*h ≤ 4*h+2)
    (two : (e₁+a₁)*h + (e₁-ζ+α) = 2*h+1)
    (three : (2+e₂+a₁)*h ≤ 4*h+2)
    (four : (e₂+a₂)*h + a₂ = 2*h+1) :
    e₁ = 1 ∧ a₁ = 1 ∧ e₂ = 1 ∧ a₂ = 1 ∧ α = ζ := by
  have := capacity hh one
  have := capacity hh three
  have := fullPair hh (by omega) two
  have := fullPair hh (by omega) four
  omega

/-- Changes 5 and 6 restore the original heights. A persists from
step 5 to step 6 and E persists from step 3 through step 5. -/
theorem six_changes {e₁ a₁ e₂ a₂ a₃ e₃ α ζ : Nat} (hh : 3 ≤ h)
    (ha : α ≤ a₁) (he : ζ ≤ e₁)
    (one : (3+e₁)*h ≤ 4*h+2)
    (two : (e₁+a₁)*h + (e₁-ζ+α) = 2*h+1)
    (three : (2+e₂+a₁)*h ≤ 4*h+2)
    (four : (e₂+a₂)*h + a₂ = 2*h+1)
    (six : (e₃+a₃)*h + e₃ = 2*h+1) :
    e₁ = 1 ∧ a₁ = 1 ∧ e₂ = 1 ∧ a₂ = 1 ∧ a₃ = 1 ∧ e₃ = 1 ∧ α = ζ := by
  have := four_changes hh ha he one two three four
  have := fullPair hh (by omega) six
  omega

/-- A pair of equal bits can be realized using the two ends of the same
interval of length 2h+1. The four intermediate heights and the two
restorations use only h and h+1. -/
theorem pair_placement {b : Nat} (hb : b ≤ 1) :
    (h+1-b = h ∨ h+1-b = h+1) ∧ (h+b = h ∨ h+b = h+1) ∧
    h+1-b + h ≤ 2*h+1 ∧ h+1-b + (h+b) = 2*h+1 ∧
    h + (h+b) ≤ 2*h+1 ∧ h + (h+1) = 2*h+1 ∧
    h+h ≤ 2*h+1 ∧ h+1+h = 2*h+1 := by omega

/-- In a gap no wider than a room, with h=5, its width specifies both
multiplicities uniquely. This also works for an empty gap. -/
theorem unique_counts {s' t' : Nat} (hw : w ≤ 22)
    (old : 5*s+6*t = w) (new : 5*s'+6*t' = w) : s = s' ∧ t = t' := by
  have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases this with ht | ht | ht | ht <;> omega

/-- Replacing t tall requests by s short ones can never increase their
number if the original multiplicity is less than h. -/
theorem shrink (ht : t < h) (space : h*s ≤ (h+1)*t) : s ≤ t := by
  apply Classical.byContradiction
  intro hn
  have := Nat.mul_le_mul_left h (show t+1 ≤ s by omega)
  rw [Nat.add_mul, Nat.one_mul] at space
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

/-- The gap has x unchanged short requests and y unchanged tall ones.
First the t tall requests shrink to s' short ones. Then the s short
ones grow to t' tall ones. Only the first and last slots are full.
Counts follow heights, and the intermediate capacity orders them. -/
theorem swap_counts {x y s' t' : Nat} (hw : w ≤ 22)
    (old : 5*(x+s)+6*(y+t) = w)
    (middle : 5*(x+s+s')+6*y ≤ w)
    (new : 5*(x+s')+6*(y+t') = w) :
    s' = s ∧ t' = t ∧ s ≤ t := by
  have := unique_counts hw old new
  have hsmall : t < 5 := by omega
  have := shrink (s := s) hsmall (by omega)
  omega

/-- For a full room the same conclusion holds for all h ≥ 3. In
particular, no uniqueness claim for narrow gaps is needed at h=3. -/
theorem swap_room {x y s' t' : Nat} (hh : 3 ≤ h)
    (old : h*(x+s)+(h+1)*(y+t) = 4*h+2)
    (middle : h*(x+s+s')+(h+1)*y ≤ 4*h+2)
    (new : h*(x+s')+(h+1)*(y+t') = 4*h+2) :
    s' = s ∧ t' = t ∧ s ≤ t := by
  have := fullRoom hh old
  have := fullRoom hh new
  have hs : s' = s := by omega
  rw [Nat.mul_add (h+1)] at old
  rw [Nat.mul_add h (x+s), hs] at middle
  exact ⟨hs, by omega, shrink (h := h) (s := s) (t := t) (by omega) (by omega)⟩

/-- All four oppositely colored pairs have been tested. There are at
least as many tall as short requests. A tie forces equal track counts. -/
theorem balance {s₁ s₂ t₁ t₂ : Nat}
    (h₁ : s₁ ≤ t₁) (h₂ : s₁ ≤ t₂) (h₃ : s₂ ≤ t₁) (h₄ : s₂ ≤ t₂) :
    s₁+s₂ ≤ t₁+t₂ ∧
    (s₁+s₂ = t₁+t₂ → s₁ = s₂ ∧ s₂ = t₁ ∧ t₁ = t₂) := by omega

/-- A balanced full room contains one request on each track. -/
theorem initialization {s₁ s₂ t₁ t₂ : Nat} (hh : 3 ≤ h)
    (load : h*(s₁+s₂)+(h+1)*(t₁+t₂) = 4*h+2)
    (h₁ : s₁ ≤ t₁) (h₂ : s₁ ≤ t₂) (h₃ : s₂ ≤ t₁) (h₄ : s₂ ≤ t₂) :
    s₁ = 1 ∧ s₂ = 1 ∧ t₁ = 1 ∧ t₂ = 1 := by
  have := fullRoom hh load
  have := balance h₁ h₂ h₃ h₄
  omega

/-- Every gap of intermediate positive width costs at least one unit
of excess in the total tall count over the total short count. -/
theorem gap_cost {s₁ s₂ t₁ t₂ : Nat} (hw : w ≤ 22)
    (load : 5*(s₁+s₂)+6*(t₁+t₂) = w)
    (h₁ : s₁ ≤ t₁) (h₂ : s₁ ≤ t₂) (h₃ : s₂ ≤ t₁) (h₄ : s₂ ≤ t₂) :
    s₁+s₂ ≤ t₁+t₂ ∧ (w = 0 ∨ w = 22 ∨ s₁+s₂+1 ≤ t₁+t₂) := by
  have := balance h₁ h₂ h₃ h₄
  omega

/-- If the final boundary is between the two walls of each initial
block at the same offset p, the gap across their common cut has length
at most 22, even before imposing restrictions on either internal gap. -/
theorem acrossCut {l₁ g₁ r₁ l₂ p : Nat}
    (size : l₁ + g₁ + r₁ = 22)
    (end₁ : p ≤ l₁+5+g₁) (start₂ : l₂+5 ≤ p) : r₁ + l₂ ≤ 22 := by omega

/-- Count a full room by its width. The two components of a pair count
the short and tall test requests, respectively. -/
def room (g : Nat × Nat) : Nat := if 5*g.1+6*g.2 = 22 then 1 else 0

/-- An incomplete gap has at most one short request and at least twice as
many tall ones. This charge also covers zero-length gaps. -/
theorem local_charge (g : Nat × Nat) (hw : 5*g.1+6*g.2 ≤ 22)
    (hc : 5*g.1+6*g.2 = 0 ∨ 5*g.1+6*g.2 = 22 ∨ g.1+1 ≤ g.2) :
    2*g.1 ≤ g.2 + 2*room g := by
  unfold room
  split
  · have := unique_counts (s := g.1) (t := g.2) (s' := 2) (t' := 2)
      (w := 22) (by decide) (by omega) (by decide)
    omega
  · omega

/-- A run with n retained blocks has 2n requests of each size. Omitting
the two exterior margins costs at most four short requests. -/
theorem run_bound (gaps : List (Nat × Nat))
    (bounds : ∀ g ∈ gaps, 5*g.1 + 6*g.2 ≤ 22 ∧
      (5*g.1+6*g.2 = 0 ∨ 5*g.1+6*g.2 = 22 ∨ g.1+1 ≤ g.2))
    (shorts : 2*n ≤ (gaps.map Prod.fst).sum + 4)
    (talls : (gaps.map Prod.snd).sum ≤ 2*n) :
    n ≤ (gaps.map room).sum + 4 := by
  have hc : 2*(gaps.map Prod.fst).sum ≤ (gaps.map Prod.snd).sum + 2*(gaps.map room).sum := by
    clear shorts talls
    induction gaps with
    | nil => simp
    | cons g gs ih =>
      have hg := bounds g (by simp)
      have := local_charge g hg.1 hg.2
      have := ih (fun x hx => bounds x (by simp [hx]))
      simp only [List.map_cons, List.sum_cons]
      omega
  omega


/-- Charge the widths of nonempty gaps of width less than 22 to surplus
tall requests at the initial checkpoint. The two components are the
short and tall counts. -/
theorem total_width (gaps : List (Nat × Nat))
    (bounds : ∀ g ∈ gaps, 5*g.1+6*g.2 ≤ 22 ∧ g.1 ≤ g.2 ∧
       (g.1 = g.2 → 5*g.1+6*g.2 = 0 ∨ 5*g.1+6*g.2 = 22)) :
    5*(gaps.map Prod.fst).sum + 6*(gaps.map Prod.snd).sum + 22*(gaps.map Prod.fst).sum ≤
    22*(gaps.map room).sum + 22*(gaps.map Prod.snd).sum := by
  induction gaps with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨hw,hs,he⟩ := bounds g (by simp)
    have h := ih (fun x hx => bounds x (by simp [hx]))
    have localBound : 5*g.1+6*g.2 + 22*g.1 ≤ 22*room g + 22*g.2 := by
      unfold room
      split <;> omega
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Global count in the array with height-32 blocks. The assumptions
give wall and run counts, coverage of test space, the two inventories
and the checkpoint loss. The conclusion charges missing triples only
once for a lost room, regardless of the number of checkpoints. -/
theorem array_bound {u D L F b v m deficit so tother : Nat} (hh : 1 ≤ u) (hl : L ≤ 2*u)
    (walls : F ≤ 4*u*D+32) (bad : b ≤ 6*F+10*D+32) (runs : v ≤ b+D+1)
    (gaps : List (Nat × Nat))
    (bounds : ∀ g ∈ gaps, 5*g.1+6*g.2 ≤ 22 ∧ g.1 ≤ g.2 ∧
       (g.1 = g.2 → 5*g.1+6*g.2 = 0 ∨ 5*g.1+6*g.2 = 22))
    (shorts : (gaps.map Prod.fst).sum + so = 2*m)
    (talls : (gaps.map Prod.snd).sum + tother = 2*m)
    (outside : 5*so + 6*tother ≤ 22*(b+v)+D)
    (loss : deficit ≤ m - (gaps.map room).sum + 55*L*D) :
    m - (gaps.map room).sum ≤ 373*u*D + 2425 ∧ deficit ≤ 483*u*D + 2425 := by
  have hw := total_width gaps bounds
  have du : D ≤ u*D := Nat.le_mul_of_pos_left D hh
  have ld := Nat.mul_le_mul_right D hl
  simp only [Nat.mul_assoc] at walls loss ld ⊢
  have h : 22*(m - (gaps.map room).sum) ≤ 22*(b+v+so)+D := by omega
  omega


end DSA.Hardness.Swap
