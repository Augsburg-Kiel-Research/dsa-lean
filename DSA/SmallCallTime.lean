/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallCall

@[expose] public section

/-!
# Size invariant for both ledgers

The total number of entries plus unprocessed jobs never grows. Every
entry consists of two items whose sizes are bounded by the initial input.
-/
namespace DSA.Machine.Boxing.Fine
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box.Fine (Ledger)
namespace Walk
open Box.Fine (jobs names)

open Stack

def short (n : ℕ) (u : Ledger Item) :=
  ∀ e ∈ u, bits itemCode e.1 ≤ n ∧ bits itemCode e.2 ≤ n

def valid (n : ℕ) (p : Core) :=
  bits configCode p.1 ≤ n ∧ p.2.1.1.length + p.2.1.2.length + p.2.2.length ≤ n ∧
  (∀ i ∈ p.2.2, bits itemCode i ≤ n) ∧ short n p.2.1.1 ∧ short n p.2.1.2

theorem initial (p : Core) : valid (bits coreCode p) p := by
  have ha := Cslib.Encoding.length_le_length_encList pairCode p.2.1.1
  have hb := Cslib.Encoding.length_le_length_encList pairCode p.2.1.2
  have hj := Cslib.Encoding.length_le_length_encList itemCode p.2.2
  simp only [valid,bits,coreCode,banksCode,ledgerCode,length_encProd]
  refine ⟨by omega,by omega,fun i hi => ?_,fun e he => ?_,fun e he => ?_⟩
  · have := length_le_encList_of_mem itemCode hi
    omega
  · have := length_le_encList_of_mem pairCode he
    simp only [pairCode,length_encProd] at this ⊢
    unfold bits
    omega
  · have := length_le_encList_of_mem pairCode he
    simp only [pairCode,length_encProd] at this ⊢
    unfold bits
    omega

variable {n : ℕ} {p : Core}

theorem branch_valid (h : valid n p) : valid n (branch p).2 := by
  have hi (i : Item) (hi : i ∈ items p) : bits itemCode i ≤ n := by
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
      exact ((List.mem_append.mp he).elim (h.2.2.2.1 e) (h.2.2.2.2 e)).1
    exact h.2.2.1 i hi
  have hlen : (inherited p).length ≤ (hit p).length :=
    (List.length_filter_le _ _).trans (List.length_take_le _ _)
  have he : (hit p).length + (unhit p).length = p.2.2.length := Outer.split_length (project p)
  refine ⟨h.1,?_,fun i hi => h.2.2.1 _ (List.mem_filter.mp hi).1,h.2.2.2.2,?_⟩
  · change p.2.1.2.length + (p.2.1.1 ++ inherited p).length + (unhit p).length ≤ _
    rw [List.length_append]
    have := h.2.1
    omega
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h.2.2.2.1 e he
  have hh := Bool.and_eq_true_iff.mp (List.mem_filter.mp he).2
  exact ⟨hi _ (of_decide_eq_true hh.1),hi _ (of_decide_eq_true hh.2)⟩

theorem filter_valid (h : valid n p) (test : Item → Bool) :
    valid n (p.1,p.2.1,p.2.2.filter test) :=
  ⟨h.1,(Nat.add_le_add_left (List.length_filter_le _ _) _).trans h.2.1,
    fun _ hi => h.2.2.1 _ (List.mem_filter.mp hi).1,h.2.2.2⟩

def small (x y : Task) := valid (bits coreCode x.2) y.2 ∧
  (y.1 = x.1 ∨ y.1 = [] ∨ ∃ p, valid (bits coreCode x.2) p ∧ y.1 = marks p)

theorem child_small (x y : Task) (h : small x y) : ∀ z ∈ children y, small x z := by
  intro z hz
  unfold children at hz
  split at hz
  · contradiction
  split at hz
  · obtain rfl := List.mem_singleton.mp hz
    exact ⟨branch_valid h.1,Or.inr (Or.inr ⟨y.2,h.1,rfl⟩)⟩
  · simp only [dispatch,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · exact ⟨filter_valid h.1 _,Or.inr (Or.inl rfl)⟩
    · exact ⟨filter_valid h.1 _,h.2⟩


theorem short_bound {u : Ledger Item} (h : short n u) (hl : u.length ≤ n) :
    bits ledgerCode u ≤ n * (2*(3*n+1)+1) := by
  apply length_encList_le_mul pairCode hl
  intro e he
  have ht := h e he
  rw [pairCode,length_encProd]
  unfold bits at ht
  omega

theorem core_bound :
    ∃ b, PolyBounded (bits coreCode) b ∧
      ∀ p q, valid (bits coreCode p) q → bits coreCode q ≤ b p := by
  have hn : PolyBounded (bits coreCode) (bits coreCode) := PolyBounded.self
  have h₁ := hn.mul (((PolyBounded.const 2).mul (((PolyBounded.const 3).mul hn).add
    (PolyBounded.const 1))).add (PolyBounded.const 1))
  have h₂ := hn.mul (((PolyBounded.const 2).mul hn).add (PolyBounded.const 1))
  have hb := (((PolyBounded.const 2).mul h₁).add (PolyBounded.const 1)).add h₁
  refine ⟨_,(((PolyBounded.const 2).mul hn).add (PolyBounded.const 1)).add
    ((((PolyBounded.const 2).mul hb).add (PolyBounded.const 1)).add h₂),?_⟩
  intro p q h
  obtain ⟨hu,hl,hj,he,hf⟩ := h
  rw [bits,coreCode,length_encProd,length_encProd,banksCode,length_encProd]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _
        (short_bound he (by omega))) _) (short_bound hf (by omega)))) _)
      (length_encList_le_mul itemCode ((Nat.le_add_left _ _).trans hl) hj))

theorem execute_time : ComputableInPolyTime execute code resultCode := by
  obtain ⟨b,hb,hb'⟩ := core_bound
  obtain ⟨f,hf,hf'⟩ := Stack.image_bound marks_time hb hb'
  have hn : PolyBounded (bits code) (bits code) := PolyBounded.self
  have hs : PolyBounded (bits code) (fun x => bits coreCode x.2) :=
    hn.mono fun _ => length_le_encProd_right _ _ _
  have hm := (((PolyBounded.const 2).mul (hn.add (hf.comp (g := Prod.snd) hs))).add
    (PolyBounded.const 1)).add (hb.comp (g := Prod.snd) hs)
  apply collect_time.comp
  apply Stack.visit_time children_time work_time count_time small
    (fun x => ⟨initial x.2,Or.inl rfl⟩) child_small hm
  intro x y h
  rw [bits,code,length_encProd]
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _) (hb' _ _ h.1)
  rcases h.2 with he | he | ⟨p,hp,he⟩
  · rw [he]
    exact (length_le_encProd_left _ coreCode x).trans (Nat.le_add_right _ _)
  · rw [he,length_encList]; simp
  · rw [he]
    exact (hf' _ _ hp).trans (Nat.le_add_left _ _)


end Walk
end DSA.Machine.Boxing.Fine
