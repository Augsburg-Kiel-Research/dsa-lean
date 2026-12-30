/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.UnitRAMSweep

@[expose] public section

/-!
# Grouping bounded rows and recovering their internal addresses

The row quotient selects a band. The remainder is the permanent
address in the component. We scan the list of arrivals once per
possible quotient, independently of the numerical input peak.
-/
namespace DSA.Box.Fast
open Finset Algorithm
variable {ι : Type} {X : Instance ι} {b s m n d R : ℕ} {u : ℚ} {ms : List ℚ}
    {xs ys zs : List ι}

def layers (X : Instance ι) (b : ℕ) (c : ι → ℕ) : ℕ → List ι → List (List ι)
  | 0, _ => []
  | n+1, xs =>
    let p : ι → Bool := fun i => decide (c i / b = n)
    components X (xs.filter p) ++ layers X b c n (xs.filter (fun i => !p i))

def SingleBand (b : ℕ) (c : ι → ℕ) (boxes : List (List ι)) :=
  ∀ l ∈ boxes, ∀ i ∈ l, ∀ j ∈ l, c i / b = c j / b

variable {c : ι → ℕ}

theorem distinct {i j : ι} (h : c i / b = c j / b) (hne : c i ≠ c j) :
    c i % b ≠ c j % b := by
  intro he
  apply hne
  calc
    c i = c i % b + b * (c i / b) := (Nat.mod_add_div _ _).symm
    _ = c j % b + b * (c j / b) := by rw [he,h]
    _ = c j := Nat.mod_add_div _ _

theorem layers_spec (hb : 0 < b) (ho : Arrivals X xs)
    (hc : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → X.Meet i j → c i ≠ c j)
    (hn : ∀ i ∈ xs, c i / b < n) :
    Bands X b c xs (layers X b c n xs) ∧ SingleBand b c (layers X b c n xs) := by
  induction n generalizing xs with
  | zero =>
    have he : xs = [] := by
      by_contra h
      obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil xs h
      exact Nat.not_lt_zero _ (hn i hi)
    rw [he,layers]
    exact ⟨by constructor <;> simp,by simp [SingleBand]⟩
  | succ n ih =>
    let p : ι → Bool := fun i => decide (c i / b = n)
    let top := xs.filter p
    let rest := xs.filter (fun i => !p i)
    have htop : ∀ i ∈ top, c i / b = n :=
      fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2
    have hrest : ∀ i ∈ rest, c i / b < n := by
      intro i hi
      simp [rest,p] at hi
      have := hn i hi.1
      omega
    have ha := components_spec (List.Pairwise.filter p ho)
    obtain ⟨hd,hb'⟩ := ih (xs := rest) (List.Pairwise.filter _ ho)
      (fun i hi j hj => hc i (List.mem_filter.mp hi).1 j (List.mem_filter.mp hj).1) hrest
    rw [layers]
    have ht (l : List ι) (hl : l ∈ components X top) (i : ι) (hi : i ∈ l) : i ∈ top :=
      ha.perm.mem_iff.mp (List.mem_flatten.mpr ⟨l,hl,hi⟩)
    have hs (l : List ι) (hl : l ∈ components X top) (i : ι) (hi : i ∈ l)
        (j : ι) (hj : j ∈ l) : c i / b = c j / b :=
      (htop i (ht l hl i hi)).trans (htop j (ht l hl j hj)).symm
    refine ⟨⟨?_,?_,?_⟩,fun l hl => (List.mem_append.mp hl).elim (hs l) (hb' l)⟩
    · rw [List.flatten_append]
      exact (ha.perm.append hd.perm).trans (List.filter_append_perm p xs)
    · intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · refine ⟨ha.nonempty l hl, fun i => c i % b, fun i _ => Nat.mod_lt _ hb, ?_⟩
        intro i hi j hj hij hm
        exact distinct (hs l hl i hi j hj)
          (hc i (List.mem_filter.mp (ht l hl i hi)).1 j (List.mem_filter.mp (ht l hl j hj)).1 hij hm)
      · exact hd.room l hl
    · intro t k h
      rw [units_append]
      by_cases hkn : k ≤ n
      · rw [ha.zero t (fun i hi hi' => (h i (List.mem_filter.mp hi).1 hi').not_ge
          (by rw [htop i hi]; exact hkn)), Nat.zero_add]
        exact hd.count t k (fun i hi => h i (List.mem_filter.mp hi).1)
      · have h₁ := ha.one t
        have h₂ := hd.count t n (fun i hi _ => hrest i hi)
        exact (Nat.add_le_add h₁ h₂).trans (by omega)

def auxiliary (X : Instance ι) (b : ℕ) (c : ι → ℕ) (n : ℕ) (xs : List ι) :=
  layers X b c n ((byStart X).sort xs)

variable [DecidableEq ι]

theorem auxiliary_spec (h : Low X R xs.toFinset c) (hb : 0 < b)
    (hn : ∀ i ∈ xs, c i < n) :
    let a := auxiliary X b c n xs
    Bands X b c xs a ∧ SingleBand b c a ∧
      ∀ t, committed X b t a ≤ units (active X t) xs + (3*R + b) := by
  have hp := (byStart X).perm xs
  obtain ⟨hh,hs⟩ := layers_spec (c:=c) (n:=n) hb (arrivals X xs)
    (fun i hi j hj => h.proper i (List.mem_toFinset.mpr (hp.mem_iff.mp hi)) j
      (List.mem_toFinset.mpr (hp.mem_iff.mp hj)))
    (fun i hi => lt_of_le_of_lt (Nat.div_le_self _ _) (hn i (hp.mem_iff.mp hi)))
  have ha : Bands X b c xs (auxiliary X b c n xs) :=
    ⟨hh.perm.trans hp,hh.room,fun t k h => hh.count t k (fun i hi => h i (hp.mem_iff.mp hi))⟩
  refine ⟨ha,hs,?_⟩
  intro t
  let M := units (active X t) xs + 3*R
  have hl : (here X xs.toFinset t).card ≤ units (active X t) xs := by
    have he : here X xs.toFinset t = (xs.filter (active X t)).toFinset := by
      ext i
      simp [here,active]
    rw [he]
    exact List.toFinset_card_le _
  have hn := ha.count t (M / b + 1) (fun i hi hit => by
    have hlow := h.bound i (List.mem_toFinset.mpr hi) t hit
    have hm : c i ≤ M := by unfold M; omega
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hm))
  exact (Nat.mul_le_mul_left b hn).trans (by
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact Nat.add_le_add_right (Nat.mul_div_le M b) _)

end DSA.Box.Fast
