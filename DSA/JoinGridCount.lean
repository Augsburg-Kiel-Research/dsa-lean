/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinGridGap

@[expose] public section

/-!
# Counting occupied and vacant addresses

At each time one cell of the array indexes one occupied unit address,
whether the cell itself, a preceding pair, or a following triple is
active. The vacancies witnessed by distinct triples are distinct.
-/

namespace DSA.Join.Grid

variable {a b H : ℕ} (ha : 3 ∣ a) (hb : 2 ∣ b) {z : Job a b → ℕ}

def token (t : ℕ) (c : Cell a b) : Job a b × ℕ :=
  if t ≤ c.1.val then
    (.inr (.inl (c.1,⟨c.2.val/2, by omega⟩)),c.2.val%2)
  else if a + c.2.val < t then
    (.inr (.inr (⟨c.1.val/3, by omega⟩,c.2)),c.1.val%3)
  else (.inl c,0)

def decode (p : Job a b × ℕ) : ℕ × ℕ :=
  match p.1 with
  | .inl c => (c.1.val,c.2.val)
  | .inr (.inl r) => (r.1.val,2*r.2.val+p.2)
  | .inr (.inr u) => (3*u.1.val+p.2,u.2.val)

theorem token_eq (t : ℕ) (c : Cell a b) : decode (token ha hb t c) = (c.1.val,c.2.val) := by
  unfold token
  split_ifs <;> simp [decode,Nat.div_add_mod]

theorem token_injective (t : ℕ) : Function.Injective (token ha hb t) := by
  intro c d h
  have he := congrArg decode h
  rw [token_eq,token_eq] at he
  exact Prod.ext (Fin.ext (Prod.mk.inj he).1) (Fin.ext (Prod.mk.inj he).2)

theorem token_valid (t : ℕ) (ht : t < a+b) (c : Cell a b) :
    let p := token ha hb t c
    first p.1 ≤ t ∧ t < last p.1 ∧ p.2 < width p.1 := by
  unfold token
  split_ifs <;> simp only [first,last,width,Sum.elim_inl,Sum.elim_inr] <;> omega

namespace Placed
variable (h : Placed z H)
include h

theorem occupied (ha : 3 ∣ a) (hb : 2 ∣ b) :
    ∃ r : Fin (a+b) → Cell a b → Fin H,
      (∀ t, Function.Injective (r t)) ∧ ∀ (t : Fin (a+b)) c, Used z t (r t c) := by
  let p := fun t : Fin (a+b) => token ha hb t.val
  let u := fun t c => z (p t c).1 + (p t c).2
  have hh (t : Fin (a+b)) (c : Cell a b) : Holds z (p t c).1 (u t c) :=
    ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (token_valid ha hb t.val t.isLt c).2.2 _⟩
  let r := fun t c => (⟨u t c,(hh t c).2.trans_le (h.top _)⟩ : Fin H)
  refine ⟨r,?_,?_⟩
  · intro t c d he
    have hu : u t c = u t d := congrArg Fin.val he
    obtain ⟨hc₁,hc₂,_⟩ := token_valid ha hb t.val t.isLt c
    obtain ⟨hd₁,hd₂,_⟩ := token_valid ha hb t.val t.isLt d
    have he₁ : (p t c).1 = (p t d).1 := h.unique _ _ _ (hh t c)
      (by rw [hu]; exact hh t d) (hc₁.trans_lt hd₂) (hd₁.trans_lt hc₂)
    unfold u at hu
    rw [he₁] at hu
    exact token_injective ha hb t.val (Prod.ext he₁ (Nat.add_left_cancel hu))
  · intro t c
    obtain ⟨hc₁,hc₂,_⟩ := token_valid ha hb t.val t.isLt c
    exact ⟨(p t c).1,hc₁,hc₂,hh t c⟩

theorem count (ha : 3 ∣ a) (hb : 2 ∣ b) :
    (a+b)*(a*b)+(a/3)*b ≤ (a+b)*H := by
  obtain ⟨r,hr,hu⟩ := h.occupied ha hb
  choose t q ht hq hv using h.vacancy
  let x := fun p : Fin (a+b) × Cell a b => (p.1,r p.1 p.2)
  let y : Triple a b → Fin (a+b) × Fin H := fun u =>
    (⟨t u,ht u⟩,⟨q u,(hq u).2.trans_le (h.top _)⟩)
  have hx : Function.Injective x := by
    rintro ⟨i,c⟩ ⟨j,d⟩ h
    obtain ⟨rfl,h'⟩ := Prod.mk.inj h
    exact congrArg (Prod.mk i) (hr i h')
  have hy : Function.Injective y := by
    intro u v he
    have e : q u = q v := congrArg (fun w => w.2.val) he
    have h' := h.unique _ _ _ (hq u) (show Holds z (.inr (.inr v)) (q u) by rw [e]; exact hq v)
      (by simp [first,last]) (by simp [first,last])
    exact Sum.inr.inj (Sum.inr.inj h')
  have hxy (p : Fin (a+b) × Cell a b) (v : Triple a b) (he : x p = y v) : False := by
    have h' := hu p.1 p.2
    have he₁ : p.1.val = t v := congrArg (fun w => w.1.val) he
    have he₂ : (r p.1 p.2).val = q v := congrArg (fun w => w.2.val) he
    rw [he₁,he₂] at h'
    exact hv v h'
  have hg : Function.Injective (Sum.elim x y) := by
    rintro (p|u) (p'|u') he
    · exact congrArg Sum.inl (hx he)
    · exact (hxy p u' he).elim
    · exact (hxy p' u he.symm).elim
    · exact congrArg Sum.inr (hy he)
  simpa only [Cell,Triple,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using
    Fintype.card_le_of_injective _ hg

end Placed
end DSA.Join.Grid
