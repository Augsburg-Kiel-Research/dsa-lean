/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallLayer

@[expose] public section

/-!
# Allocating the residual requests of a balanced tree

Each level may consume two blocks of vacancies. The left and right
subtrees share their offers since their intervals are disjoint.
-/
namespace DSA.Box.Fine

variable {ι : Type} {X : Instance ι} {b s d : ℕ} {u v : Ledger ι}
    {r xs ys : List ι}

theorem residual_subset (X : Instance ι) (hb : 0 < b) (hs : 0 < s) (n : ℕ)
    (ms : List ℚ) (xs : List ι) : (balanced X b s n ms xs).residual ⊆ xs := by
  induction n generalizing xs ms with
  | zero => simp [balanced]
  | succ n ih =>
    rw [balanced]
    split
    · simp
    · rename_i m rs _
      let mid := xs.filter (active X m)
      have hh : ∀ i ∈ mid, X.Active i m := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
      intro i hi
      simp only [Cohort.join,List.mem_append] at hi
      rcases hi with h | h | h
      · exact (List.mem_filter.mp ((cohort_correct hb hs hh).residual_mem h)).1
      · exact (List.mem_filter.mp (List.mem_filter.mp (ih _ _ h)).1).1
      · exact (List.mem_filter.mp (List.mem_filter.mp (ih _ _ h)).1).1

def layers (X : Instance ι) (b s : ℕ) : ℕ → List ℚ → List ι → List ι → Ledger ι
  | 0, _, _, _ => []
  | n+1, ms, xs, free =>
    match ms.drop (ms.length / 2) with
    | [] => []
    | m :: rs =>
      let limit := 2 * allowance b s
      let g := cohort X b s (xs.filter (active X m))
      let remaining := xs.filter (fun i => !(active X m i))
      let left := layers X b s n (ms.take (ms.length/2))
        (remaining.filter (before X m)) (free.drop limit)
      let right := layers X b s n rs
        (remaining.filter (fun i => !before X m i)) (free.drop limit)
      fill X b s (free.take limit) g.residual ++ (left ++ right)

variable [DecidableEq ι]

theorem Layer.either (h : Layer X b d r xs u) (g : Layer X b d r ys v) {m : ℚ}
    (hl : ∀ i ∈ xs, X.stop i ≤ m) (hr : ∀ i ∈ ys, m ≤ X.start i) :
    Layer X b d r (xs++ys) (u++v) := by
  have he (t : ℚ) : live X t (u++v) = live X t u ∨ live X t (u++v) = live X t v := by
    rw [live_add]
    rcases lt_or_ge t m with ht | ht
    · left
      rw [live_vanish (fun i hi ha => ht.not_ge ((hr i (g.perm.mem_iff.mp hi)).trans ha.1)),
        List.append_nil]
    · right
      rw [live_vanish (fun i hi ha => ha.2.not_ge ((hl i (h.perm.mem_iff.mp hi)).trans ht)),
        List.nil_append]
  refine ⟨by rw [jobs_add]; exact h.perm.append g.perm,?_,?_,?_⟩
  · intro i hi
    simp only [names_add,List.mem_append] at hi ⊢
    exact hi.elim (fun hi => by have := h.owns i hi; tauto)
      (fun hi => by have := g.owns i hi; tauto)
  · intro t i
    rcases he t with hu | hv
    · rw [hu]
      apply (h.count t i).trans
      by_cases hi : i ∈ xs <;> simp [hi]
    · rw [hv]
      apply (g.count t i).trans
      by_cases hi : i ∈ ys <;> simp [hi]
  · intro t
    rcases he t with hu | hv
    · rw [hu]; exact h.price t
    · rw [hv]; exact g.price t

theorem layers_spec (hb : 0 < b) (hs : 0 < s) (n : ℕ) (ms : List ℚ)
    (hn : (balanced X b s n ms xs).residual.Nodup)
    (hd : allowance b s ≤ d ∨ 2 * allowance b s * n ≤ r.length) :
    Layer X b (d*n) r (balanced X b s n ms xs).residual (layers X b s n ms xs r) := by
  induction n generalizing ms xs r with
  | zero => exact layer_empty _ _ _ _
  | succ n ih =>
    rw [balanced] at hn ⊢
    rw [layers]
    cases he : ms.drop (ms.length/2) with
    | nil => exact layer_empty _ _ _ _
    | cons m rs =>
      rw [he] at hn
      let K := allowance b s
      let lim := 2*K
      let mid := xs.filter (active X m)
      let other := xs.filter (fun i => !active X m i)
      let lo := other.filter (before X m)
      let hi := other.filter (fun i => !before X m i)
      have hm : ∀ i ∈ mid, X.Active i m := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
      have hh := cohort_correct hb hs hm
      have hd' : K ≤ d ∨ 2*K*n ≤ (r.drop lim).length := by
        rw [List.length_drop]
        change K ≤ d ∨ 2*K*(n+1) ≤ r.length at hd
        rw [Nat.mul_succ] at hd
        unfold lim
        omega
      have h₀ : K - min K ((r.take lim).length/2) ≤ d := by
        rw [List.length_take]
        change K ≤ d ∨ 2*K*(n+1) ≤ r.length at hd
        rw [Nat.mul_succ] at hd
        unfold lim
        omega
      change ((cohort X b s mid).residual ++
        ((balanced X b s n (ms.take (ms.length/2)) lo).residual ++
          (balanced X b s n rs hi).residual)).Nodup at hn
      obtain ⟨hn₀,hn₁,_⟩ := List.nodup_append.mp hn
      obtain ⟨hnl,hnr,_⟩ := List.nodup_append.mp hn₁
      have fl := ih _ hnl hd'
      have fr := ih _ hnr hd'
      have ft := fl.either fr (m := m) (fun i h =>
        of_decide_eq_true (List.mem_filter.mp (residual_subset X hb hs _ _ lo h)).2) (by
          intro i h
          have hg := residual_subset X hb hs _ _ hi h
          simp only [hi,other,List.mem_filter,Bool.not_eq_true',active,before,
            decide_eq_false_iff_not] at hg
          exact le_of_not_gt (fun hs' => hg.1.2 ⟨hs'.le,lt_of_not_ge hg.2⟩))
      have fm := layer_fill hb hs (fun i hi => hm i (hh.residual_mem hi))
        (group_residual b s (byStart X) (byStop X) mid) hn₀ h₀
      have hf := fm.join ft hn
      rw [List.take_append_drop, Nat.add_comm d,← Nat.mul_succ] at hf
      exact hf

end DSA.Box.Fine
