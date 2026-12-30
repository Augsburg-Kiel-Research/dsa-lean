/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMNode

@[expose] public section

/-!
# All nonempty calls in the median recursion

The schedule follows exactly the order of Fast.run. The list
of calls therefore also accounts for jobs hitting no mark at
one or several levels. An empty child invokes no subroutine.
-/
namespace DSA.RAM.Boxing
open Block Box
open Box.Fast (Visit Plan Invariant split run Node capacity rowCount)
open Strips (width narrow two)
variable {n a W k i b s M R d : ℕ} {l r c : ℕ → ℕ} {X : Instance ℕ}
    {xs ys zs : List ℕ} {ms : List ℚ} {A : Finset ℕ} {v : Visit}

def gaps (X : Instance ℕ) (ms : List ℚ) (solve : List ℕ → List Call) :
    ℕ → List ℕ → List Call
  | 0, _ => []
  | k+1, xs =>
    let p := Fast.bucket X ms k
    solve (xs.filter p) ++ gaps X ms solve k (xs.filter fun i => !p i)

def schedule (X : Instance ℕ) (l r : ℕ → ℕ) (b s W : ℕ) :
    ℕ → Finset ℕ → (ℕ → ℕ) → List ℕ → List Call
  | 0, _, _, _ | _, _, _, [] => []
  | d+1, A, c, j::ys =>
    let xs := j::ys
    let p := split X b s A c xs
    let solve := schedule X l r b s W d p.carry p.color
    calls X l r b s W A c xs ++ gaps X p.marks solve (p.marks.length+1) p.rest

def ledger (W : ℕ) (p : Plan ℕ) := (p.visits.map (charge W)).sum

theorem gaps_checked {f : List ℕ → Plan ℕ} {g : List ℕ → List Call}
    (h : ∀ ys, ys.Sublist xs → (∃ k, ∀ i ∈ ys, key ms (X.start i) = k) →
      Checked (g ys) (ledger W (f ys))) :
    Checked (gaps X ms g n xs) (ledger W (Fast.collect X A c ms f n xs)) := by
  induction n generalizing xs with
  | zero => exact Checked.nil _
  | succ k ih =>
    let p := Fast.bucket X ms k
    let left := xs.filter p
    let right := xs.filter fun i => !p i
    have h₁ (i : ℕ) (hi : i ∈ left) : (key ms (X.start i)).length = k :=
      of_decide_eq_true (List.mem_filter.mp hi).2
    have ha := h left List.filter_sublist (by
      by_cases he : left = []
      · exact ⟨[],by simp [he]⟩
      obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil left he
      exact ⟨_,fun i hi => Fast.same_gap ((h₁ i hi).trans (h₁ j hj).symm)⟩)
    have hb := ih (xs:=right) (fun ys hy => h ys (hy.trans List.filter_sublist))
    rw [gaps,Fast.collect]
    apply (ha.append hb).weaken
    simp [ledger,Fast.merge,p,left,right]

theorem schedule_checked (hx : Recover.Ranked X l r) (hb : 0 < b) (hs : 0 < s)
    (hR : R = budget (b*s*s)) (h : Invariant X R A c xs) (hf : Fits l r b s R W A xs) :
    Checked (schedule X l r b s W d A c xs) (ledger W (Fast.run X b s d A c xs)) := by
  induction d generalizing A c xs with
  | zero => exact Checked.nil _
  | succ d ih =>
    cases xs with
    | nil => exact Checked.nil _
    | cons i ys =>
      let xs := i::ys
      let p := split X b s A c xs
      have hp := Fast.split_spec hb hs hR h
      have h₁ := calls_checked hx hb hs hR (by simp) h hf
      have h₂ := gaps_checked (W:=W) (X:=X) (ms:=p.marks) (A:=p.carry) (c:=p.color)
        (n:=p.marks.length+1) (xs:=p.rest) (f:=Fast.run X b s d p.carry p.color)
        (g:=schedule X l r b s W d p.carry p.color)
        (fun zs hz hk => ih (hp.next zs ⟨hz,hk⟩).1 (hf.child hp hz))
      rw [schedule,Fast.run]
      exact h₁.append h₂

theorem ledger_eq (W : ℕ) (p : Plan ℕ) :
    ledger W p = 5*rate W*(p.visits.map Visit.scans).sum := by
  unfold ledger
  generalize p.visits = vs
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih,mul_add,charge,mul_assoc 5 _ v.scans]

end DSA.RAM.Boxing
