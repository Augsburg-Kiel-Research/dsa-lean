/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallPieces

@[expose] public section

/-!
# Sharpened unit-request bound

At size b, the multiplicative factor is 1 + 2/s and the additive loss
is 24 b s (10 + 2 floor(log₂(b s²))). Distinct labels are used as box
names, independently of any coincidences among the job data.
-/
namespace DSA.Box.Fine

def loss (b s : ℕ) := cap b s + cap b s

theorem loss_eq (b s : ℕ) :
    loss b s = 24 * b * s * (10 + 2 * (b*s*s).log2) := by
  unfold loss cap allowance levels
  ring

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {b s : ℕ} {xs : List ι}

structure UnitBoxes (X : Instance ι) (b s : ℕ) (xs : List ι) (boxes : List (List ι)) : Prop where
  perm : boxes.flatten.Perm xs
  room : ∀ ys ∈ boxes, Room X b ys
  load : ∀ t, s * committed X b t boxes ≤
    (s+2) * units (active X t) xs + s * loss b s

def unit (X : Instance ι) (b s : ℕ) (xs : List ι) :=
  let v := assign X b s xs
  auxiliary X v.1 ++ v.2

theorem unit_spec (X : Instance ι) (hb : 0 < b) (hs : 0 < s) (hn : xs.Nodup) :
    UnitBoxes X b s xs (unit X b s xs) := by
  let v := assign X b s xs
  obtain ⟨hg,hc⟩ := assign_spec X hb hs hn
  let aux := auxiliary X v.1
  change UnitBoxes X b s xs (aux ++ v.2)
  refine ⟨?_,?_,?_⟩
  · rw [List.flatten_append]
    exact ((auxiliary_perm X v.1).append_right _).trans hg.perm
  · intro ys hy
    exact (List.mem_append.mp hy).elim (fun h => auxiliary_room hc h)
      (fun h => short_room X (hg.sized ys h))
  · intro t
    have he : committed X b t (aux ++ v.2) =
        committed X b t aux + committed X b t v.2 := by
      simp only [committed, units_append, Nat.mul_add]
    rw [he]
    have h₁ := hg.load t
    have h₂ := Nat.mul_le_mul_left s (auxiliary_load hc t)
    unfold loss
    simp only [Nat.mul_add] at h₁ h₂ ⊢
    dsimp only [data,aux,v] at h₁ h₂ ⊢
    omega

end DSA.Box.Fine
