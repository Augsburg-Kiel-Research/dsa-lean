/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.TwoCompile

@[expose] public section

/-!
# Load of two-height comparisons

For each rank, think of the two tested roles as sharing one extra
unit. The first pair of changes redistributes these units according
to the bits. The two following pairs exchange and restore the heights.
Every individual change is monotone, even during a class switch.
-/

namespace DSA.Hardness.Two
open Finset
open Tests (Bit Along along_append along_cons along_nil)

variable {m h : ℕ}

private def total (F : Fin 4 → Fin m → ℕ) := ∑ a, ∑ x, F a x

private theorem base_total (m h : ℕ) :
    total (m := m) (fun a _ => SwapTable.base h a) = m*(4*h+2) := by
  simp only [total,SwapTable.base,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum]
  exact congrArg (m * ·) (SwapTable.full h 0)

private def state (h : ℕ) (a b : Fin 4) (f g : Fin m → ℕ) (r : Fin 4) (x : Fin m) :=
  if r = a then h + f x else if r = b then h + g x else SwapTable.base h r

private theorem state_le (h : ℕ) (a b : Fin 4) {f g f' g' : Fin m → ℕ}
    (hf : f ≤ f') (hg : g ≤ g') : state h a b f g ≤ state h a b f' g' := by
  intro r x
  unfold state
  split_ifs
  · exact Nat.add_le_add_left (hf x) _
  · exact Nat.add_le_add_left (hg x) _
  · exact le_rfl

private theorem state_total {a b : Fin 4} (ha : SwapTable.base h a = h)
    (hb : SwapTable.base h b = h+1) (f g : Fin m → ℕ) :
    total (state h a b f g) + m = m*(4*h+2) + (∑ x, f x) + ∑ x, g x := by
  have ne : a ≠ b := by intro e; subst b; omega
  have e (r : Fin 4) (x : Fin m) :
      state h a b f g r x + (if r = b then 1 else 0) =
        SwapTable.base h r + (if r = a then f x else 0) + (if r = b then g x else 0) := by
    by_cases hr : r = a
    · simp [state,hr,ne,ha]
    by_cases hs : r = b
    · simp [state,hs,Ne.symm ne,hb]
      omega
    simp [state,hr,hs]
  have sums := sum_congr (s₁ := univ) rfl (fun x _ =>
    sum_congr (s₁ := univ) rfl (fun r _ => e r x))
  simp only [sum_add_distrib] at sums
  simp at sums
  rw [← base_total m h,total,total,sum_comm]
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum] using sums

private theorem first_change {a b : Fin 4} {f g t : Fin m → ℕ}
    {F : Fin 4 → Fin m → ℕ}
    (hr : ∀ r x, F r x = if r = a then h+t x else state h a b f g r x) :
    F = state h a b t g := by
  funext r x
  by_cases he : r = a <;> simp [hr, state, he]

private theorem second_change {a b : Fin 4} (ne : a ≠ b) {f g t : Fin m → ℕ}
    {F : Fin 4 → Fin m → ℕ}
    (hr : ∀ r x, F r x = if r = b then h+t x else state h a b f g r x) :
    F = state h a b f t := by
  funext r x
  by_cases he : r = b <;> simp [hr, state, he, Ne.symm ne]

private theorem bits_total (f : Bit m) :
    (∑ x, f.get x) + (∑ x, (1-f.get x)) = m := by
  rw [← sum_add_distrib]
  exact (sum_const_nat (m := 1) (fun x _ => by have := f.bound x; omega)).trans
    (by simp)

private def Safe (h : ℕ) (l : List (Change m)) : Prop :=
  ∀ (F : ℕ → Fin 4 → Fin m → ℕ) (n : ℕ), n%2 = 0 →
    Along (fun j (s : Change m) => ∀ a x, F (j+1) a x =
      if a = s.role then s.height h x else F j a x) n l →
    F n = (fun a _ => SwapTable.base h a) →
    F (n+l.length) = (fun a _ => SwapTable.base h a) ∧ (n+l.length)%2 = 0 ∧
      ∀ j, n ≤ j → j < n+l.length →
        (F j ≤ F (j+1) ∨ F (j+1) ≤ F j) ∧ total (F (j+1)) ≤ m*(4*h+2) ∧
          m*(4*h+2) ≤ total (F (j+1)) + m ∧
          ((j+1)%2 = 0 → total (F (j+1)) = m*(4*h+2))

private theorem Safe.append {l r : List (Change m)} (hl : Safe h l) (hr : Safe h r) :
    Safe h (l ++ r) := by
  intro F n hn instr start
  obtain ⟨il,ir⟩ := along_append.mp instr
  obtain ⟨mid,hm,left⟩ := hl F n hn il start
  obtain ⟨final,hf,right⟩ := hr F _ hm ir mid
  rw [List.length_append, ← Nat.add_assoc]
  refine ⟨final,hf,?_⟩
  intro j hj hj'
  rcases lt_or_ge j (n+l.length) with hlt | hge
  · exact left j hj hlt
  · exact right j hge hj'

private theorem six_safe {a b : Fin 4} (ha : SwapTable.base h a = h)
    (hb : SwapTable.base h b = h+1) {f g : Bit m}
    (balance : (∑ x, f.get x) = ∑ x, g.get x) :
    Safe h (six a b f g) := by
  intro F n hn instr start
  have ne : a ≠ b := by intro e; subst b; omega
  simp only [six,along_cons,along_nil,and_true,Change.height] at instr
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆⟩ := instr
  let z : Fin m → ℕ := fun _ => 0
  let u : Fin m → ℕ := fun _ => 1
  let v : Fin m → ℕ := fun x => 1-g.get x
  have s₀ : F n = state h a b z u := by
    funext r x
    rw [start]
    by_cases hr : r = a
    · simp [state,hr,z,ha]
    by_cases hs : r = b
    · simp [state,hs,u,hb,Ne.symm ne]
    simp [state,hr,hs]
  have s₁ : F (n+1) = state h a b z v :=
    second_change ne (g := u) (fun r x => by rw [e₁,s₀])
  have s₂ : F (n+2) = state h a b f.get v :=
    first_change (f := z) (fun r x => by rw [e₂,s₁])
  have s₃ : F (n+3) = state h a b f.get z :=
    second_change ne (g := v) (fun r x => by rw [e₃,s₂])
  have s₄ : F (n+4) = state h a b u z :=
    first_change (f := f.get) (fun r x => by rw [e₄,s₃])
  have s₅ : F (n+5) = state h a b z z :=
    first_change (f := u) (fun r x => by rw [e₅,s₄])
  have s₆ : F (n+6) = state h a b z u :=
    second_change ne (g := z) (fun r x => by rw [e₆,s₅])
  have h₀ : (∑ x, z x) = 0 := by simp [z]
  have h₁ : (∑ x, u x) = m := by simp [u]
  have he : (∑ x, f.get x) + (∑ x, v x) = m := by rw [balance]; exact bits_total g
  have zf : z ≤ f.get := fun _ => Nat.zero_le _
  have fu : f.get ≤ u := f.bound
  have zv : z ≤ v := fun _ => Nat.zero_le _
  have vu : v ≤ u := fun _ => Nat.sub_le _ _
  have zu := zf.trans fu
  refine ⟨s₆.trans (s₀.symm.trans start),by change (n+6)%2 = 0; omega,?_⟩
  intro j hj hj'
  change j < n+6 at hj'
  rcases (show j = n ∨ j = n+1 ∨ j = n+2 ∨ j = n+3 ∨ j = n+4 ∨ j = n+5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · rw [s₀,s₁]
    refine ⟨.inr (state_le h a b le_rfl vu),?_⟩
    have := state_total ha hb z v
    omega
  · rw [s₁,s₂]
    refine ⟨.inl (state_le h a b zf le_rfl),?_⟩
    have := state_total ha hb f.get v
    omega
  · rw [s₂,s₃]
    refine ⟨.inr (state_le h a b le_rfl zv),?_⟩
    have := state_total ha hb f.get z
    omega
  · rw [s₃,s₄]
    refine ⟨.inl (state_le h a b fu le_rfl),?_⟩
    have := state_total ha hb u z
    omega
  · rw [s₄,s₅]
    refine ⟨.inr (state_le h a b zu le_rfl),?_⟩
    have := state_total ha hb z z
    omega
  · rw [s₅,s₆]
    refine ⟨.inl (state_le h a b le_rfl zu),?_⟩
    have := state_total ha hb z u
    omega

private theorem switch_safe (h m : ℕ) : Safe h (switch m) := by
  intro F n hn instr start
  simp only [switch,along_cons,along_nil,and_true,Change.height] at instr
  have mid : F (n+1) = fun a _ => SwapTable.base h a := by
    funext a x
    rw [instr.1,start]
    split
    · subst a; rfl
    · rfl
  have final : F (n+2) = fun a _ => SwapTable.base h a := by
    funext a x
    rw [instr.2,mid]
    split
    · subst a; rfl
    · rfl
  refine ⟨final,by change (n+2)%2 = 0; omega,?_⟩
  intro j hj hj'
  change j < n+2 at hj'
  rcases (show j = n ∨ j = n+1 by omega) with rfl | rfl
  · rw [start,mid,base_total]
    exact ⟨.inl le_rfl, le_rfl, Nat.le_add_right _ _,fun _ => rfl⟩
  · rw [mid,final,base_total]
    exact ⟨.inl le_rfl, le_rfl, Nat.le_add_right _ _,fun _ => rfl⟩

private theorem gate_safe (h : ℕ) (b : Gate m) (hv : b.Valid) (hb : b.Balanced) :
    Safe h b.steps := by
  cases b with
  | link => exact switch_safe h m
  | check a b f g =>
    have diff : ∀ a b : Fin 4, a.val+1 = b.val ∨ b.val+1 = a.val →
        tall b = !tall a := by decide
    have base : ∀ r : Fin 4, SwapTable.base h r = if tall r then h+1 else h := by
      have e : ∀ r : Fin 4, SwapTable.bonus 0 r = if tall r then 1 else 0 := by decide
      intro r
      rw [SwapTable.base,SwapTable.height,e]
      split <;> rfl
    have he := diff a b hv
    change (∑ x, f.get x) = ∑ x, g.get x at hb
    simp only [Gate.steps]
    split
    · rename_i ht
      apply six_safe (by simp [base,he,ht]) (by simp [base,ht])
      simp only [complement_get]
      have := bits_total f
      have := bits_total g
      omega
    · rename_i ht
      exact six_safe (by simp [base,ht]) (by simp [base,he,ht]) hb

private theorem all_safe (h : ℕ) (G : List (Gate m)) (hv : ∀ b ∈ G, Gate.Valid b)
    (hb : ∀ b ∈ G, Gate.Balanced b) : Safe h (steps G) := by
  induction G with
  | nil =>
    intro F n hn _ start
    exact ⟨start, hn, fun j hj hj' => False.elim (not_lt_of_ge hj hj')⟩
  | cons b G ih =>
    change Safe h (b.steps ++ steps G)
    simp only [List.forall_mem_cons] at hv hb
    exact (gate_safe h b hv.1 hb.1).append (ih hv.2 hb.2)

/-- The load and the direction of change after each instruction. -/
theorem level_bounds (G : List (Gate m)) (q h : ℕ) (hm : 0 < m) (hh : 3 ≤ h)
    (hv : ∀ b ∈ G, Gate.Valid b) (hb : ∀ b ∈ G, Gate.Balanced b)
    (i : ℕ) (hi : i < (steps G).length) :
    let F := level (steps G) q h hm hh
    (F i ≤ F (i+1) ∨ F (i+1) ≤ F i) ∧ (∑ a, ∑ x, F (i+1) a x) ≤ m*(4*h+2) ∧
      m*(4*h+2) ≤ (∑ a, ∑ x, F (i+1) a x) + m ∧
      ((i+1)%2 = 0 → (∑ a, ∑ x, F (i+1) a x) = m*(4*h+2)) := by
  exact ((all_safe h G hv hb _ 0 rfl (level_along _ q h hm hh)
    (level_zero _ q h hm hh)).2.2 i (Nat.zero_le _) (by omega))

end DSA.Hardness.Two
