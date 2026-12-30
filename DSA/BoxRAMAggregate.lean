/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMVisits

@[expose] public section

/-!
# Aggregate bound on all five families of machine calls

The theorem counts actual binary RAM execution times, including
the compiled control flow and the halt of each invocation. This
bound concerns the calls on their specified tapes. It does not
charge the construction of the tapes, sorting, or the recursion
controller.
-/
namespace DSA.RAM.Boxing
open Block Box
open Box.Fast (Visit Plan Invariant split run Node capacity rowCount)
open Strips (width narrow two)
variable {n a W k i b s M R d : ℕ} {l r c : ℕ → ℕ} {X : Instance ℕ}
    {xs ys zs : List ℕ} {ms : List ℚ} {A : Finset ℕ} {v : Visit}

def room (b s n m : ℕ) := 3+5*n+4*budget (b*s*s)+b*s+m
def recover (X : Instance ℕ) (l r : ℕ → ℕ) (b s m : ℕ) (xs : List ℕ) : Call :=
  let v := (Fast.plan X b s xs).out
  let n := rowCount b s xs.length
  let W := Recover.room b s xs.length m
  ⟨Recover.program,Recover.input X l r v.2 b n v.1.residual,
    Recover.code v.2 b 1 (Fast.auxiliary X b v.2 n v.1.residual),Recover.fuel v.1.residual.length W⟩

def sequence (X : Instance ℕ) (l r : ℕ → ℕ) (b s m : ℕ) (xs : List ℕ) :=
  let n := xs.length
  let W := room b s n m
  schedule X l r b s W n.size ∅ (fun _ => 0) ((byStart X).sort xs) ++
    [recover X l r b s m xs]

def bound (b s n m : ℕ) :=
  5*rate (room b s n m)*(37500000*b^8*s^16*n*(n.size+1)^3) +
    rate (Recover.room b s n m)*(n+1)

variable {m : ℕ}

theorem recovery_checked (h : Recover.Ranked X l r) (hb : 0 < b) (hs : 0 < s)
    (hd : xs.Nodup) (hw : ∀ i ∈ xs, i ≤ m ∧ l i ≤ m ∧ r i ≤ m) :
    Checked [recover X l r b s m xs] (rate (Recover.room b s xs.length m)*(xs.length+1)) := by
  refine Checked.one (Recover.residual_spec h hb hs hd hw).2 ?_
  have hp := (Fast.locate_spec X hb hs hd).2.2.valid.1.perm.length_eq
  rw [List.length_append] at hp
  exact recover_cost (W:=Recover.room b s xs.length m) (Nat.le.intro hp)

theorem sequence_checked (h : Recover.Ranked X l r) (hb : 0 < b) (hs : 0 < s)
    (hd : xs.Nodup) (hw : ∀ i ∈ xs, i ≤ m ∧ l i ≤ m ∧ r i ≤ m) :
    Checked (sequence X l r b s m xs) (bound b s xs.length m) := by
  let ys := (byStart X).sort xs
  let n := xs.length
  let W := room b s n m
  have hp : ys.Perm xs := (byStart X).perm _
  have hi : Invariant X (budget (b*s*s)) ∅ (fun _ => 0) ys :=
    ⟨Fast.arrivals X xs,⟨by simp,by simp⟩,by simp,by simp [changing,touching]⟩
  have hf : Fits l r b s (budget (b*s*s)) W ∅ ys := by
    refine ⟨?_,hp.nodup_iff.mpr hd,?_,by simp⟩
    · simp [W,room,n,hp.length_eq]
    · intro i hi
      obtain ⟨h₁,h₂,h₃⟩ := hw i (hp.mem_iff.mp hi)
      unfold W room
      omega
  have hc := schedule_checked (d:=n.size) h hb hs rfl hi hf
  have he : Fast.run X b s n.size ∅ (fun _ => 0) ys = Fast.plan X b s xs :=
    (Fast.plan_eq X b s hd).symm
  rw [he,ledger_eq] at hc
  have hv := (Fast.counts X hb hs hd).2.2
  have ha : ((Fast.plan X b s xs).visits.map Visit.scans).sum ≤
      37500000*b^8*s^16*n*(n.size+1)^3 :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hv)
  exact (hc.weaken (Nat.mul_le_mul_left _ ha)).append (recovery_checked h hb hs hd hw)

def Call.runtime (e : Call) := (runFor e.program e.input e.fuel).time

theorem Checked.runtime {z : List Call} (h : Checked z n) :
    (z.map Call.runtime).sum ≤ n := by
  apply le_trans _ h.cost
  have hv := h.valid
  clear h
  induction z with
  | nil => simp [spent]
  | cons e z ih =>
    rw [spent,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (hv e List.mem_cons_self).2.2
      (ih fun a ha => hv a (List.mem_cons_of_mem _ ha))

theorem aggregate (h : Recover.Ranked X l r) (hb : 0 < b) (hs : 0 < s)
    (hd : xs.Nodup) (hw : ∀ i ∈ xs, i ≤ m ∧ l i ≤ m ∧ r i ≤ m) :
    let z := sequence X l r b s m xs
    (∀ e ∈ z, e.valid) ∧ (z.map Call.runtime).sum ≤ bound b s xs.length m ∧
    UnitBoxes X b s xs (Fast.groups (Fast.locate X b s xs)) ∧
    Fast.LocatedCorrect X b (Fast.locate X b s xs) := by
  have hseq := sequence_checked h hb hs hd hw
  have hloc := Fast.locate_spec X hb hs hd
  exact ⟨hseq.valid,hseq.runtime,hloc.1,hloc.2.1⟩

end DSA.RAM.Boxing
