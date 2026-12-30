/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinVacancies

@[expose] public section

/-!
# Every feasible insertion order belongs to the catalog

At step i the fillers have total height r⌊(n−i)/r⌋. Among the
remaining gaps, at most D+r can have a nonzero remainder modulo r.
The estimate is applied to both orders of the central requests.
-/

namespace DSA.Join.Gaps
open Finset

variable {S : State} {n i r D U A : ℕ} {x : Fin n → ℕ}

def taken (x : Fin n → ℕ) (i q : ℕ) := ∃ j : Fin n, j.val < i ∧ x j = q

structure OrderFits (x : Fin n → ℕ) (r D : ℕ) : Prop where
  inj : Function.Injective x
  lt : ∀ j, x j < n+D
  fill : ∀ i, i < n → Fill (n+D) r ((n-i)/r) (taken x i)

theorem crooked_bound (hr : 0 < r) (hi : i < n)
    (h : Vacant S (n+D) i (taken x i))
    (hf : Fill (n+D) r ((n-i)/r) (taken x i)) : (crooked S r).card ≤ D+r := by
  have hc := Nat.mul_le_mul_right r (h.fit hr hf)
  have he := Nat.mod_add_div (n-i) r
  rw [mul_comm r] at he
  have hh := Nat.mod_lt (n-i) hr
  have hv := h.room
  have hb := remainder S r
  omega

theorem suffix (hr : 0 < r) (hu : n ≤ A*U) (ha : D+r ≤ A)
    (hf : OrderFits x r D) (k : ℕ) (hk : k+i = n)
    (h : Vacant S (n+D) i (taken x i)) :
    (List.ofFn x).drop i ∈ words r A U k S := by
  induction k generalizing i S with
  | zero =>
    have he : i = n := by omega
    rw [he,words,List.drop_eq_nil_of_le (by simp)]
    exact mem_singleton_self _
  | succ k ih =>
    have hi : i < n := by omega
    let j : Fin n := ⟨i,hi⟩
    have hc := h.card
    have hv : S.card ≤ A*U ∧ (crooked S r).card ≤ A :=
      ⟨by omega,(crooked_bound hr hi h (hf.fill i hi)).trans ha⟩
    have hp : ¬ taken x i (x j) := by
      rintro ⟨l,hl,he⟩
      rw [hf.inj he] at hl
      exact Nat.lt_irrefl _ hl
    obtain ⟨g,hg,h₁,h₂⟩ := h.cover _ (hf.lt j) hp
    let d := x j - g.1
    have hd : d < g.2 := by unfold d; omega
    have hq : g.1+d = x j := Nat.add_sub_of_le h₁
    have he (q : ℕ) : taken x (i+1) q ↔ taken x i q ∨ q = g.1+d := by
      rw [hq]
      constructor
      · rintro ⟨l,hl,rfl⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hlt | hle
        · exact Or.inl ⟨l,hlt,rfl⟩
        · exact Or.inr (congrArg x (Fin.ext hle))
      · rintro (⟨l,hl,rfl⟩|rfl)
        · exact ⟨l,by omega,rfl⟩
        · exact ⟨j,Nat.lt_succ_self _,rfl⟩
    have he' : (List.ofFn x).drop i = (g.1+d) :: (List.ofFn x).drop (i+1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hi),List.getElem_ofFn,hq]
    rw [he',words,ite_eq_left hv]
    exact mem_biUnion.mpr ⟨g,hg,mem_biUnion.mpr ⟨d,mem_range.mpr hd,
      mem_image.mpr ⟨_,ih (by omega) (h.next hg hd he),rfl⟩⟩⟩

theorem recorded (hr : 0 < r) (hu : n ≤ A*U) (ha : D+r ≤ A) (hf : OrderFits x r D) :
    List.ofFn x ∈ words r A U n (start (n+D)) := by
  simpa using suffix hr hu ha hf n (Nat.add_zero _) (start_vacant _)

end DSA.Join.Gaps
