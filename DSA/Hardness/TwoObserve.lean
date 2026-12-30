/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.TwoLogical
public import DSA.Hardness.SwapTable

@[expose] public section

/-!
# Reading six changes

In each even checkpoint a full room contains two tall and two short
requests. The unaffected roles have one of each height. After two
changes, fullness therefore gives equality of the two bits.
-/

namespace DSA.Hardness.Two
open Tests Finset

variable {m q h n : ℕ} {R : Type} {a b : Fin 4} {f g : Bit m}

abbrev normal (m h : ℕ) : Levels m := fun a _ => SwapTable.base h a

structure Observe (r : History m R) (q h n : ℕ) (s : Change m) : Prop where
  ht : ∀ a i, r.ht (n+1) a i = if a = s.role then s.height h i else r.ht n a i
  inj : Inj (r.x (n+1))
  stay : ∀ a, a ≠ s.role → r.x (n+1) a = r.x n a
  order : ∀ i, s.delay q (r.x n s.role i) ≤ s.delay q (r.x (n+1) s.role i)
  full : (n+1) % 2 = 0 → ∀ i, (∑ a, r.ht (n+1) a (r.x (n+1) a i)) = 4*h+2

variable {r : History m R} {s : Change m}

theorem Observe.moves (obs : Observe r q h n s) (ord : s.byClass = false)
    (side : s.role = a ∨ s.role = b) : PairMove a b (r.x n) (r.x (n+1)) := by
  refine ⟨fun i ha hb => obs.stay i (by grind), ?_, ?_⟩
  · by_cases e : a = s.role
    · simpa [e,Change.delay,ord] using obs.order
    · rw [obs.stay a e]; exact fun _ => le_rfl
  · by_cases e : b = s.role
    · simpa [e,Change.delay,ord] using obs.order
    · rw [obs.stay b e]; exact fun _ => le_rfl

theorem PairMove.trans {x y z : Map4 m R} (p : PairMove a b x y) (t : PairMove a b y z) :
    PairMove a b x z :=
  ⟨fun i ha hb => (t.other i ha hb).trans (p.other i ha hb),
    fun i => (p.first i).trans (t.first i), fun i => (p.second i).trans (t.second i)⟩

private theorem sum_base (h : ℕ) : (∑ i, SwapTable.base h i) = 4*h+2 := by
  rw [Fin.sum_univ_four]
  change h+1+(h+0)+(h+1)+(h+0) = _
  omega

private theorem bonus_short {a : Fin 4} (ha : tall a = false) :
    SwapTable.base h a = h := by
  fin_cases a <;> first | rfl | contradiction

private theorem bonus_tall {a : Fin 4} (ha : tall a = true) :
    SwapTable.base h a = h+1 := by
  fin_cases a <;> first | rfl | contradiction

theorem six_read (ha : tall a = false) (hb : tall b = true) (even : n % 2 = 0)
    (start : r.ht n = normal m h)
    (run : Along (Observe r q h) n (six a b f g)) :
    r.ht (n+6) = normal m h ∧ Inj (r.x (n+2)) ∧ Inj (r.x (n+6)) ∧
    PairMove a b (r.x n) (r.x (n+2)) ∧ PairMove a b (r.x (n+2)) (r.x (n+6)) ∧
    ∀ i, f.get (r.x (n+2) a i) = g.get (r.x (n+2) b i) := by
  have ne : a ≠ b := by intro e; rw [e,hb] at ha; contradiction
  simp only [six,along_cons] at run
  obtain ⟨s₁,s₂,s₃,s₄,s₅,s₆,_⟩ := run
  refine ⟨?_,s₂.inj,s₆.inj,
    (s₁.moves rfl (.inr rfl)).trans (s₂.moves rfl (.inl rfl)),
    ((s₃.moves rfl (.inr rfl)).trans (s₄.moves rfl (.inl rfl))).trans
      ((s₅.moves rfl (.inl rfl)).trans (s₆.moves rfl (.inr rfl))),?_⟩
  · funext i j
    rw [s₆.ht,s₅.ht,s₄.ht,s₃.ht,s₂.ht,s₁.ht,start]
    by_cases ia : i = a
    · subst i; simp [normal,Change.height,ne,bonus_short ha]
    by_cases ib : i = b
    · subst i; simp [normal,Change.height,bonus_tall hb]
    simp [ia,ib]
  · intro j
    let x := r.x (n+2) a j
    let y := r.x (n+2) b j
    have entry (i : Fin 4) :
        r.ht (n+2) i (r.x (n+2) i j) + (if i = b then g.get y else 0) =
          SwapTable.base h i + (if i = a then f.get x else 0) := by
      rw [s₂.ht,s₁.ht,start]
      by_cases ia : i = a
      · subst i; simp [Change.height,ne,bonus_short ha,x]
      by_cases ib : i = b
      · subst i
        simp [Change.height,ia,bonus_tall hb,y]
        have := g.bound (r.x (n+2) b j)
        omega
      simp [normal,ia,ib]
    have eq := sum_congr (s₁ := univ) rfl (fun i _ => entry i)
    rw [sum_add_distrib,sum_add_distrib,sum_base,s₂.full (by omega) j] at eq
    simpa [x,y] using eq.symm

end DSA.Hardness.Two
