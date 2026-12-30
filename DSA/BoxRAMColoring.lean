/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMColor

@[expose] public section

/-!
# Applying the compiled row allocator to the unit grouping

The touches emitted by mark discovery select the inherited rows.
The returned sequence equals the row numbers computed by extend
on the arrival order, with no hypothesis of distinct endpoints.
-/
namespace DSA.RAM.Rows
open Block Finset
open Box (here)
open Box.Algorithm
open Strips (width narrow two)
open Recover (Store Cmd Reg Base get got get_spec)
open scoped DSA.RAM.Block
variable {n a e j W u k i : ℕ} {l r c m : ℕ → ℕ} {X : Instance ℕ}
    {xs ys zs : List ℕ} {I : Input} {s t : Store} {F G : Finset ℕ}

def forbidden (l r c : ℕ → ℕ) (xs ys : List ℕ) :=
  (ys.filter fun e => (Marks.status l r e xs).used).map c

theorem forbidden_eq (h : Recover.Ranked X l r) (c : ℕ → ℕ) (xs ys : List ℕ) :
    (forbidden l r c xs ys).toFinset = (used X ys.toFinset xs).image c := by
  have he : (ys.filter fun e => (Marks.status l r e xs).used).toFinset = used X ys.toFinset xs := by
    ext i
    rw [List.mem_toFinset,List.mem_filter]
    constructor
    · exact fun hh => (Marks.used_iff h hh.1).mp hh.2
    · intro hi
      have hi' := List.mem_toFinset.mp (mem_filter.mp hi).1
      exact ⟨hi',(Marks.used_iff h hi').mpr hi⟩
  rw [forbidden,List.toFinset_map,he]

def descending (X : Instance ℕ) (xs : List ℕ) :=
  xs.mergeSort fun i j => decide (X.start j ≤ X.start i)

theorem descending_sorted (X : Instance ℕ) (xs : List ℕ) : sorted X (descending X xs) := by
  apply List.Pairwise.imp _ (List.pairwise_mergeSort
    (le := fun i j => decide (X.start j ≤ X.start i)) _ _ xs)
  · intro _ _ h
    exact of_decide_eq_true h
  · intro _ _ _ hij hjk
    exact decide_eq_true (le_trans (of_decide_eq_true hjk) (of_decide_eq_true hij))
  · intro i j
    simp [le_total]

theorem extend_spec (h : Recover.Ranked X l r) (hd : zs.Nodup)
    (ha : 2+ys.length+2*zs.length ≤ W) (hw : short l r W zs) (hy : ∀ i ∈ ys, c i ≤ W)
    (xs : List ℕ) :
    let fs := forbidden l r c xs ys
    let arrivals := (descending X zs).reverse
    let t := runFor program (tape l r W fs (descending X zs)) (fuel W fs.length zs.length)
    let f := extend X ys.toFinset c xs zs
    t.status = .halted ∧ result t = arrivals.map (fun i => (f i:ℤ)) ∧
      t.time ≤ fuel W fs.length zs.length := by
  let fs := forbidden l r c xs ys
  have hf : fs.length ≤ ys.length := by
    unfold fs forbidden
    rw [List.length_map]
    exact List.length_filter_le _ _
  have hs : ∀ i ∈ fs, i ≤ W := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact hy _ (List.mem_filter.mp hj).1
  have hp : (descending X zs).Perm zs := List.mergeSort_perm _ _
  have ht := program_spec h (descending_sorted X zs) (hp.nodup_iff.mpr hd)
    (by rw [hp.length_eq];omega) (fun i hi => hw i (hp.mem_iff.mp hi)) hs
  rw [hp.length_eq] at ht
  have he : (painted X fs.toFinset (descending X zs)).reverse =
      (descending X zs).reverse.map (fun i => (extend X ys.toFinset c xs zs i:ℤ)) := by
    rw [painted,List.map_reverse]
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [extend]
    dsimp only
    rw [ite_eq_left (hp.mem_iff.mp hi),forbidden_eq h]
    rfl
  rw [he] at ht
  exact ht

open Box.Fast (Visit)

theorem amount_le {v : Visit} {R M : ℕ} (h : v.Good R M) (hy : k ≤ v.old) :
    amount W k v.residual ≤ 128*width W * v.scans := by
  have hp : 1 ≤ v.jobs := h.1
  let x := v.residual
  have ha : 1 ≤ x+1 := Nat.succ_pos _
  have hb : 1 ≤ v.old+x+1 := Nat.succ_pos _
  have ht : k+1 ≤ v.old+1 := by omega
  have hc : k+x+2 ≤ 2*(v.old+x+1) := by omega
  have h₁ := Nat.mul_le_mul_left (x+1) hc
  have h₂ : x+1 ≤ (x+1)*(v.old+x+1) := Nat.le_mul_of_pos_right _ hb
  have hg : (x+1)*(k+x+2) ≤ 2*((x+1)*(v.old+x+1)) := by
    rw [mul_left_comm]
    exact h₁
  have hh : 24+20*(k+1)+(x+1)*(28+(k+x+2)*16) ≤ 128*v.scans := by
    let A := 2*(v.old+1) + (v.marks+1)^2 + (x+1)*(v.old+x+1)
    have hu : A ≤ v.scans := Nat.le_mul_of_pos_left _ hp
    unfold A at hu
    linarith [Nat.zero_le ((v.marks+1)^2)]
  have he := Nat.mul_le_mul_right (width W) hh
  unfold amount initial charge
  unfold x at he
  linarith

theorem aggregate {vs : List Visit} {R M : ℕ} (W : ℕ) (h : ∀ v ∈ vs, v.Good R M) :
    (vs.map fun v => amount W v.old v.residual).sum ≤
      128*width W * (vs.map Visit.scans).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,mul_add]
    exact Nat.add_le_add (amount_le (h v List.mem_cons_self) le_rfl)
      (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

end DSA.RAM.Rows
