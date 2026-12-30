/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallFees

@[expose] public section

/-!
# Boxing requests of heights one, two and three

Each of the three calls produces groups of height six. The pointwise
bound is uniform and permits superposing the active load of requests
set aside before these calls.
-/
namespace DSA.Box.Fine.Three
open Algorithm (Trays sing)
open Finset

def keys : List ℕ := [1,2,3]

def Class (x : ℚ) : Prop := x = 1 ∨ x = 2 ∨ x = 3

def key {ι : Type} (X : Instance ι) (i : ι) := ⌊X.height i⌋₊

def fee (s : ℕ) : ℚ := 2880 * s * logs s

variable {ι : Type} {X : Instance ι} {s k : ℕ} {xs : List ι}

theorem key_spec {x : ℚ} (h : Class x) : ⌊x⌋₊ ∈ keys ∧ x = (⌊x⌋₊:ℚ) := by
  rcases h with rfl | rfl | rfl <;> norm_num [keys]

theorem arity (hk : k ∈ keys) : 0 < k ∧ 0 < 6/k ∧ 6/k ≤ 6 ∧ 6/k*k = 6 := by
  simp only [keys,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl <;> decide

theorem classes (hx : ∀ i ∈ xs, Class (X.height i)) :
    ∀ i ∈ xs, key X i ∈ keys := fun i hi => (key_spec (hx i hi)).1

theorem unit_height (hx : ∀ i ∈ xs, Class (X.height i)) :
    ∀ i ∈ part xs (key X) k, Near 0 k (X.height i) := by
  intro i hi
  obtain ⟨h,h'⟩ := List.mem_filter.mp hi
  have he : X.height i = k := (key_spec (hx i h)).2.trans
    (congrArg (Nat.cast : ℕ → ℚ) (of_decide_eq_true h' : key X i = k))
  simp [Near,he,factor]

theorem fee_bound (hs : 2 ≤ s) (hk : k ∈ keys) :
    (loss (6/k) s:ℚ) * k ≤ fee s := by
  obtain ⟨_,hb,hb',he⟩ := arity hk
  let m := 6/k*s*s
  have hm : 0 < m := Nat.mul_pos (Nat.mul_pos hb (by omega)) (by omega)
  have he' : m ≤ 2^(3 + 2*(s.log2+1)) := by
    rw [pow_add,mul_comm 2 (s.log2+1),pow_mul,pow_two,← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) Nat.lt_log2_self.le) Nat.lt_log2_self.le
  have hl := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.log2_self_le hm.ne').trans he')
  have hlog : 10+2*m.log2 ≤ 20*(s.log2+1) := by omega
  have hf : loss (6/k) s * k ≤ 2880*s*(s.log2+1) := by
    rw [loss_eq]
    change 24 * (6/k) * s * (10+2*m.log2) * k ≤ _
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlog)).trans
    calc
      _ = 480*(6/k*k)*s*(s.log2+1) := by ring
      _ ≤ 2880*s*(s.log2+1) := by rw [he]
  unfold fee logs
  exact_mod_cast hf

variable [DecidableEq ι]

def groups (X : Instance ι) (s : ℕ) (xs : List ι) :=
  collect keys fun k => lift X k (6/k) s (sing (part xs (key X) k))

theorem groups_spec (hs : 2 ≤ s) (hn : xs.Nodup) (hx : ∀ i ∈ xs, Class (X.height i)) :
    Bound X 6 xs (groups X s xs) (factor s) (3*fee s) := by
  have he : 3*fee s = ∑ _ ∈ keys.toFinset, fee s := by
    rw [sum_const,nsmul_eq_mul,show keys.toFinset.card = 3 by decide]
    norm_num
  rw [he]
  apply collect_bound (tag := key X) (ks := keys) (err := fun _ => fee s)
    (by decide) (classes hx)
  intro k hk
  obtain ⟨hk',hb,_,hmul⟩ := arity hk
  have hkn : (part xs (key X) k).Nodup := hn.filter _
  obtain ⟨hg,hu⟩ := singles_spec (unit_height (k := k) hx)
  obtain ⟨hp,hl⟩ := lift_spec hkn hg (by exact_mod_cast hk') hb (by omega : 0 < s)
  have hb' : (↑(6/k:ℕ):ℚ)*k = 6 := by exact_mod_cast hmul
  rw [hb'] at hp hl
  refine ⟨hp,fun t => (hl t).trans (add_le_add ?_ (fee_bound hs hk))⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [sing,factor,Nat.cast_zero,div_zero,add_zero,one_mul] using hu t

theorem superpose (hs : 2 ≤ s) (hn : xs.Nodup) (hx : ∀ i ∈ xs, Class (X.height i))
    {C : ℚ → ℚ} {L : ℚ} (hc : ∀ t, 0 ≤ C t) (ha : ∀ t, C t + amount X xs t ≤ L) (t : ℚ) :
    C t + charge X 6 (groups X s xs).groups t ≤ factor s * L + 3*fee s := by
  have h₁ := (groups_spec hs hn hx).load t
  have h₂ := mul_le_mul_of_nonneg_left (ha t) (show 0 ≤ factor s by unfold factor; positivity)
  have h₃ := le_mul_of_one_le_left (hc t) (show 1 ≤ factor s by
    unfold factor; exact le_add_of_nonneg_right (by positivity))
  linarith

end DSA.Box.Fine.Three
