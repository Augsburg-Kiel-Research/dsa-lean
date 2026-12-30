/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepWeightedRows

@[expose] public section

/-!
# Correctness of the auxiliary extension scan

The opening-price estimate applies at the last opening because every
earlier row failed the capacity test at that point.
-/
namespace DSA.Machine.Tiny

open DSA.Box DSA.Box.Auxiliary DSA.Box.Algorithm Finset

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {tag : ι ↪ ℕ}
    {S : Finset ι} {w : ι → ℚ} {old : ℕ → ℚ} {B ε : ℚ} {n k : ℕ} {f : ι → ℕ} {i : ι}

theorem reuse (hf : Extension w S old k B ε n f) (hi : i ∉ S) {j : ℕ} (hj : j < n)
    (hp : 0 ≤ w i) (hfit : old j + added w S f j + w i ≤ B) :
    Extension w (insert i S) old k B ε n (Function.update f i j) := by
  refine ⟨hf.grows,?_,?_,?_,?_⟩
  · rw [card_insert_of_notMem hi]
    have := hf.count
    omega
  · intro l hl
    by_cases hli : l = i
    · simpa [hli] using hj
    rw [Function.update_of_ne hli]
    exact hf.bound _ ((mem_insert.mp hl).resolve_left hli)
  · intro l hl
    rw [added_insert hi]
    by_cases heq : j = l
    · subst l
      rw [ite_eq_left rfl]
      linarith
    · rw [ite_eq_right heq,zero_add]
      exact hf.fits l hl
  · intro hn
    rw [sum_insert hi]
    linarith [hf.open_cost hn]

theorem fresh (hf : Extension w S old k B ε n f) (hi : i ∉ S) (hp : 0 ≤ w i)
    (he : w i ≤ ε) (hsmall : ε ≤ B) (hzero : ∀ j, k ≤ j → old j = 0)
    (h : ¬∃ j < n, old j + added w S f j + w i ≤ B) :
    Extension w (insert i S) old k B ε (n+1) (Function.update f i n) := by
  refine ⟨hf.grows.trans (Nat.le_succ n),?_,?_,?_,?_⟩
  · rw [card_insert_of_notMem hi]
    have := hf.count
    omega
  · intro l hl
    by_cases hli : l = i
    · simp [hli]
    rw [Function.update_of_ne hli]
    exact (hf.bound _ ((mem_insert.mp hl).resolve_left hli)).trans (Nat.lt_succ_self _)
  · intro j hj
    rw [added_insert hi]
    by_cases heq : n = j
    · subst j
      have hz : added w S f n = 0 := by
        apply sum_eq_zero
        intro l hl
        exact ite_eq_right (hf.bound l hl).ne
      rw [hzero _ hf.grows,hz,ite_eq_left rfl,zero_add,add_zero]
      exact he.trans hsmall
    · rw [ite_eq_right heq,zero_add]
      exact hf.fits j (by omega)
  · intro _
    have hprev : ∀ j ∈ range n, B-ε ≤ old j + added w S f j := by
      intro j hj
      have hh : ¬ old j + added w S f j + w i ≤ B :=
        fun hx => h ⟨j,mem_range.mp hj,hx⟩
      linarith
    have hsum := sum_le_sum hprev
    rw [sum_add_distrib,added_total hf.bound,sum_const,card_range,nsmul_eq_mul] at hsum
    have hold' : ∑ j ∈ range n, old j = ∑ j ∈ range k, old j := by
      symm
      apply sum_subset (range_mono hf.grows)
      intro j _ hj
      exact hzero j (le_of_not_gt (fun h => hj (mem_range.mpr h)))
    rw [hold'] at hsum
    rw [sum_insert hi,Nat.cast_succ]
    linarith

def entries (X : Instance ι) (tag : ι ↪ ℕ) (xs : List ι) (f : ι → ℕ) :=
  xs.map fun i => (Boxing.item X tag i,f i)

theorem occupied_eq {xs : List ι} (hx : xs.Nodup) (j : ℕ) :
    occupied (entries X tag xs f) j = added X.height xs.toFinset f j := by
  rw [occupied,entries,List.map_map,← List.sum_toFinset _ hx]
  rfl

theorem updated {xs : List ι} (hi : i ∉ xs) (j : ℕ) :
    entries X tag (i::xs) (Function.update f i j) =
      (Boxing.item X tag i,j)::entries X tag xs f := by
  rw [entries,List.map_cons,Function.update_self]
  congr 1
  apply List.map_congr_left
  intro b hb
  rw [Function.update_of_ne (by rintro rfl; contradiction)]

theorem inserted (X : Instance ι) (tag : ι ↪ ℕ) (p : Initial)
    (hold : ∀ j < k, previous p j ≤ p.1) (hzero : ∀ j, k ≤ j → previous p j = 0)
    (hsmall : ε ≤ p.1) (hh : ∀ i, X.height i ≤ ε)
    {xs : List ι} (hx : xs.Nodup) :
    ∃ n f, insertAll (p,k,xs.map (Boxing.item X tag)) = (n,entries X tag xs f) ∧
      Extension X.height xs.toFinset (previous p) k p.1 ε n f := by
  induction xs with
  | nil =>
    exact ⟨k,fun _ => 0,rfl,⟨le_rfl,by simp,by simp,
      fun j hj => by simpa [added] using hold j hj,by simp⟩⟩
  | cons i xs ih =>
    obtain ⟨hi,hx⟩ := List.nodup_cons.mp hx
    obtain ⟨n,f,hf,he⟩ := ih hx
    let a := entries X tag xs f
    let u := Boxing.item X tag i
    let test := available p (n,a) u
    have hc (j : ℕ) : test j = true ↔
        previous p j + added X.height xs.toFinset f j + X.height i ≤ p.1 := by
      simp only [test,available,a,occupied_eq hx,decide_eq_true_eq]
      rfl
    have hs : insertAll (p,k,(i::xs).map (Boxing.item X tag)) =
        addOne p (n,a) u := by
      rw [insertAll,List.map_cons,List.reverse_cons,List.foldl_append,List.foldl_cons,
        List.foldl_nil]
      exact congrArg (fun s => addOne p s u) hf
    rw [hs,List.toFinset_cons]
    have hn : i ∉ xs.toFinset := by simpa
    cases hm : (List.range n).find? test with
    | some j =>
      have hj := List.mem_range.mp (List.mem_of_find?_eq_some hm)
      have hchoice : choice p (n,a) u = j := by rw [choice,hm]; rfl
      refine ⟨n,Function.update f i j,?_,reuse he hn hj (X.pos i).le
        ((hc j).mp (List.find?_some hm))⟩
      simp only [addOne,hchoice,ite_eq_right hj.ne,updated hi]
      rfl
    | none =>
      have hchoice : choice p (n,a) u = n := by rw [choice,hm]; rfl
      refine ⟨n+1,Function.update f i n,?_,fresh he hn (X.pos i).le (hh i) hsmall hzero ?_⟩
      · simp only [addOne,hchoice,updated hi]
        rfl
      · rintro ⟨j,hj,hfit⟩
        have hbad := List.find?_eq_none.mp hm j (List.mem_range.mpr hj)
        simp [(hc j).mpr hfit] at hbad

theorem previous_eq {τ : ℚ} {as xs : List ι} (ha : as.Nodup)
    (hb : ∀ i ∈ as.toFinset, f i < k) :
    previous (τ^18,Boxing.touched (Boxing.call X tag as xs f)) =
      reserve X (support X xs) as.toFinset τ k f := by
  let ys := as.filter (fun i => xs.any fun j => decide (X.Meet i j))
  have hs : ys.toFinset = touching X as.toFinset (support X xs) := by
    rw [← used_eq,used,show ys = _ from rfl,List.toFinset_filter]
  funext j
  have he (p : Initial) : previous p j = min p.1 (occupied p.2 j) := (min_def _ _).symm
  rw [he,Boxing.touched_eq]
  change min (τ^18) (occupied (entries X tag ys f) j) = _
  rw [occupied_eq (ha.filter _),hs,reserve]
  split
  · rfl
  · rename_i h
    have hz : added X.height (touching X as.toFinset (support X xs)) f j = 0 := by
      apply sum_eq_zero
      intro i hi
      exact ite_eq_right ((hb i (mem_touching.mp hi).1).trans_le (le_of_not_gt h)).ne
    rw [hz,min_eq_right (by positivity)]

end DSA.Machine.Tiny
