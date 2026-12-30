/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.Passes
public import DSA.Hardness.TestOrder

@[expose] public section

/-!
# Locking a pair during a subprogram

The same argument is used three times inside the coordinate phases
and once across the entire program. It only needs ordinary replacement
order on the two roles in question.
-/

namespace DSA.Hardness.Tests.History
open Ranks

variable {m q U n L : ℕ} {Room : Type} {h : History m Room}
    {a b : Fin 4} {l : Code m}

def Locked (h : History m Room) (a b : Fin 4) (lo hi : ℕ) :=
  ∀ r t, lo ≤ t → t ≤ hi →
    h.x t a r = h.x lo a r ∧ h.x t b r = h.x lo a r

theorem locked (hL : m ≤ 2^L) (run : Along (h.Step q U) n l)
    (oa : Ordered q a l) (ob : Ordered q b l) (fa : forward a = true) (fb : forward b = false)
    {e : ℕ} (size : e+4*L ≤ n+l.length)
    (left : ∀ j < L, h.Check b a (L-(j+1)) (n+4*j))
    (right : ∀ j < L, h.Check a b j (e+4*j)) :
    h.Locked a b (n+4*L) e := by
  intro r t hlo hhi
  let clamp (i : ℕ) := max n (min i (n+l.length))
  have stay (i) (hi : n ≤ i) (hj : i ≤ n+l.length) : clamp i = i := by
    unfold clamp; omega
  have move (d) (ord : Ordered q d l) {i j : ℕ} (hij : i ≤ j) :
      ordinary d (h.x (clamp i) d r) ≤ ordinary d (h.x (clamp j) d r) :=
    moves run ord r (by unfold clamp; omega) (by unfold clamp; omega) (by unfold clamp; omega)
  let x (i : ℕ) := (h.x (clamp i) a r).val
  let y (i : ℕ) := (h.x (clamp i) b r).val
  have hx : Monotone x := by
    intro i j hij
    simpa [ordinary,fa,x] using move a oa hij
  have hy : Antitone y := by
    intro i j hij
    have hh := move b ob hij
    simp [ordinary,fb] at hh
    unfold y; omega
  let u (j : ℕ) := n+4*j+2
  let v (j : ℕ) := e+4*(L-(j+1))+2
  have lu (j) (hj : j < L) :
      digit (y (u j)) (L-(j+1)) ≤ digit (x (u j)) (L-(j+1)) := by
    unfold x y u
    rw [stay _ (by omega) (by omega)]
    exact left j hj r
  have rv (j) (hj : j < L) :
      digit (x (v j)) (L-(j+1)) ≤ digit (y (v j)) (L-(j+1)) := by
    unfold x y v
    rw [stay _ (by omega) (by omega)]
    exact right _ (by omega) r
  have eq := lock (L := L) hx hy
    (fun i => (h.x (clamp i) a r).isLt.trans_le hL)
    (fun i => (h.x (clamp i) b r).isLt.trans_le hL)
    (left := u) (right := v)
    (by unfold u; intros; omega) (by unfold v; intros; omega) lu rv
    (by unfold u; intros; omega) hlo (by unfold v; intros; omega)
  unfold x y at eq
  rw [stay (n+4*L) (by omega) (by omega),stay t (by omega) (by omega)] at eq
  exact ⟨Fin.ext eq.2.1.symm, Fin.ext (eq.2.1.trans eq.2.2).symm⟩

end DSA.Hardness.Tests.History
