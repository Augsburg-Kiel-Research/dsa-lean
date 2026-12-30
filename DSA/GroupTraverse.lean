/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupTrace

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block


namespace Frames

variable {m n v : Mem} {I : Words} {B i j k l a d r x y h R N : ℕ}
    {u t : Fin 8} {o : Fin 3} {b : Bool}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Config ι B} {c : Call ι} {A : Finset ι}
open DSA.Machine.Boxing.Outer (Answer combine)
variable {Y Z : Answer}

variable {P Q : ℕ → Prop}

variable {u : Call ι} {S : Finset ι}

def out (C : Config ι B) (r : ℕ) (c : Call ι) := (run C.X C.tag C.τ r c).out

theorem nil_out (he : c.todo = []) (C : Config ι B) (r : ℕ) :
    out C r c = ([],[]) := by
  cases r
  · rfl
  · simp [out,run,he]

theorem branch_out (he : c.todo ≠ []) (C : Config ι B) (r : ℕ) :
    out C (r+1) c = combine (C.children c).partialOut
      (combine (out C r (C.children c).left) (out C r (C.children c).right)) := by
  unfold out
  rw [run,ite_eq_right_iff.mpr (fun h => (he (List.isEmpty_iff.mp h)).elim)]
  rfl

theorem group_count (hg : Legal C r A c) : (out C r c).2.length ≤ c.todo.length := by
  induction r generalizing c A with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    by_cases he : c.todo = []
    · rw [nil_out he]
      exact Nat.zero_le _
    obtain ⟨_,hl,hr,_⟩ := hg.fork
    have := ih hl
    have := ih hr
    have := hg.balanced
    rw [branch_out he]
    simp only [combine,List.length_append]
    omega

theorem fits_next (hf : Fits Y (c.todo.length+l) C.N) (hg : Legal C r A c) :
    Fits (combine Y (out C r c)) l C.N :=
  hf.step (Nat.add_le_add_right (Catalogue.count_le C.small hg.ready.records C.tags) _)
    (Nat.add_le_add_right (group_count hg) _)

theorem rows_both (h : rowStable C c m n) (hl : rowStable C (C.children c).left n v)
    {z : Mem} (hr : rowStable C (C.children c).right v z) : rowStable C c m z := by
  intro i hi
  have hn : i ∉ (C.children c).left.todo := fun he =>
    hi (List.mem_filter.mp (List.mem_filter.mp he).1).1
  have hu : i ∉ (C.children c).right.todo := fun he =>
    hi (List.mem_filter.mp (List.mem_filter.mp he).1).1
  exact (hr i hu).trans ((hl i hn).trans (h i hi))

theorem return_nil (he : c.todo = []) (Y : Answer) (C : Config ι B) (r : ℕ) :
    combine Y (out C r c) = Y := by simp [nil_out he,combine]

theorem return_both (he : c.todo ≠ []) (Y : Answer) (C : Config ι B) (r : ℕ) :
    combine Y (out C (r+1) c) =
      combine (combine (combine Y (C.children c).partialOut)
        (out C r (C.children c).left)) (out C r (C.children c).right) := by
  rw [branch_out he]
  simp [combine]

def Traverses (B : ℕ) (C : Config ι B) (I : Words) (r : ℕ) :=
  ∀ {m x Y A c}, Env C Y (x+basePtr C.N C.R) m → Fits Y c.todo.length C.N →
    afterTmp C.N C.R ≤ x → x+(r+1)*basePtr C.N C.R ≤ B →
    Legal C r A c → Saved C c x m →
    ∃ n, Prefix B I m n (allowance C r c) ∧ Fixed C.N C.R x m n ∧
      Env C (combine Y (out C r c)) x n ∧ rowStable C c m n

theorem traverse_nonempty (hv : Exact.Valid B I) (ih : Traverses B C I r)
    (h : Env C Y (x+basePtr C.N C.R) m) (hf : Fits Y c.todo.length C.N)
    (hx : afterTmp C.N C.R ≤ x) (hb : x+(r+1+1)*basePtr C.N C.R ≤ B)
    (hg : Legal C (r+1) A c) (p : Saved C c x m) (he : c.todo ≠ []) :
    ∃ n, Prefix B I m n (allowance C (r+1) c) ∧ Fixed C.N C.R x m n ∧
      Env C (combine Y (out C (r+1) c)) x n ∧ rowStable C c m n := by
  rw [return_both he]
  rw [Nat.succ_mul] at hb
  have he' : basePtr C.N C.R ≤ (r+1)*basePtr C.N C.R := by rw [Nat.succ_mul];omega
  obtain ⟨v,hv',ha,h₁,h₂,pl,pr⟩ := branch_visit h hv hf hx (by omega) hg p he
  obtain ⟨_,hl,hr,_⟩ := hg.fork
  have hf' := fits_fork hf hg
  have ht := Nat.le_add_right (C.children c).left.todo.length (C.children c).right.todo.length
  obtain ⟨u,hu,hd,h₃,h₄⟩ := ih h₁ (hf'.shrink ht) (by omega) (by omega) hl pl
  have pr' := pr.kept hr hl hx hd h₄
  obtain ⟨n,hn,hw,h₅,h₆⟩ := ih h₃ (fits_next hf' hl) hx (by omega) hr pr'
  have ht' := (hv'.trans hu).trans hn
  exact ⟨n,ht'.cheaper (fork_le hg he),(ha.trans hd (by omega)).trans hw,h₅,
    rows_both h₂ h₄ h₆⟩

theorem traverse (C : Config ι B) (hv : Exact.Valid B I) (r : ℕ) : Traverses B C I r := by
  induction r with
  | zero =>
    intro m x Y A c h hf hx hb hg p
    have he := hg.ready.empty C.small
    rw [return_nil he]
    exact leaf h hv hf hx hg p he
  | succ r ih =>
    intro m x Y A c h hf hx hb hg p
    by_cases he : c.todo = []
    · rw [return_nil he]
      exact leaf h hv hf hx hg p he
    exact traverse_nonempty hv ih h hf hx hb hg p he

end Frames
end DSA.RAM.Grouping
