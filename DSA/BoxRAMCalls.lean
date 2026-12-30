/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMPrice

@[expose] public section

/-!
# Concrete subroutine calls for one node

The header on the dispatch tape points past the priority list.
There is one cursor invocation per mark, including empty cohorts.
All these tapes and expected outputs are defined independently of
the RAM execution relation.
-/
namespace DSA.RAM.Boxing
open Block Box
open Box.Fast (Visit Plan Invariant split run Node capacity rowCount)
open Strips (width narrow two)
variable {n a W k i b s M R d : ℕ} {l r c : ℕ → ℕ} {X : Instance ℕ}
    {xs ys zs : List ℕ} {ms : List ℚ} {A : Finset ℕ} {v : Visit}

def discover (l r : ℕ → ℕ) (W : ℕ) (xs ys : List ℕ) : Call :=
  ⟨Marks.program,Marks.tape l r xs ys,(Marks.starts l xs:ℤ)::Marks.report l r xs ys,
    Marks.fuel W xs.length ys.length⟩

def dispatch (X : Instance ℕ) (l r : ℕ → ℕ) (W : ℕ) (ms : List ℚ) (xs : List ℕ) : Call :=
  ⟨Dispatch.program,Dispatch.tape l r ms xs,Dispatch.report X ms xs,
    Dispatch.fuel W xs.length ms.length⟩

def strip (X : Instance ℕ) (b s W : ℕ) (xs : List ℕ) : Call :=
  let ys := Strips.rest X b s xs
  let ps := Strips.trace (b*s) ys.length 0 Fast.liveAll ((byStart X).sort ys) ys
  ⟨Strips.program,Strips.stream X b s xs,Strips.words ps,Strips.fuel ys.length W⟩

def batches (X : Instance ℕ) (b s W : ℕ) (xs : List ℕ) (ps : List ℚ) : ℕ → List ℚ → List Call
  | _, [] => []
  | a, _::ms =>
    strip X b s W (xs.filter fun i => decide (Dispatch.pick X i 1 ps = a)) ::
      batches X b s W xs ps (a+1) ms

def paint (X : Instance ℕ) (l r c : ℕ → ℕ) (W : ℕ) (xs ys zs : List ℕ) : Call :=
  let fs := Rows.forbidden l r c xs ys
  let us := Rows.descending X zs
  let f := Algorithm.extend X ys.toFinset c xs zs
  ⟨Rows.program,Rows.tape l r W fs us,us.reverse.map (fun i => (f i:ℤ)),
    Rows.fuel W fs.length zs.length⟩

def visit (xs : List ℕ) (A : Finset ℕ) (p : Node ℕ) : Visit :=
  ⟨xs.length,A.card,p.marks.length,p.group.residual.length⟩

def calls (X : Instance ℕ) (l r : ℕ → ℕ) (b s W : ℕ)
    (A : Finset ℕ) (c : ℕ → ℕ) (xs : List ℕ) : List Call :=
  let p := split X b s A c xs
  let ps := Dispatch.priority (levels (b*s*s)) p.marks
  let ys := A.sort
  [discover l r W xs ys] ++ [dispatch X l r W ps xs] ++
    batches X b s W xs ps 1 ps ++ [paint X l r c W xs ys p.group.residual]

theorem strip_checked (X : Instance ℕ) (b s : ℕ) (hd : xs.Nodup)
    (hW : 2+xs.length+xs.length ≤ W) (hk : b*s ≤ W) (hx : ∀ i ∈ xs, i ≤ W) :
    Checked [strip X b s W xs] (rate W*(xs.length+1)) := by
  let ys := Strips.rest X b s xs
  let zs := (byStart X).sort ys
  have hh : zs.Perm ys := (byStart X).perm _
  have hp : Strips.Packed (Strips.stream X b s xs) (b*s) ys.length zs ys := by
    have := Strips.packed (b*s) hh.length_eq.symm
    rw [hh.length_eq] at this
    exact this
  have hy : Fast.Paired (Fast.startOrder X) (Fast.endOrder X) Fast.liveAll zs ys :=
    Fast.prepared _ _ hd (b*s*s)
  have he (l : List ℕ) : l.filter Fast.liveAll = l := List.filter_eq_self.mpr fun _ _ => rfl
  have hz : zs.Nodup := by simpa only [he] using hy.nodup
  have hl : ys.length ≤ xs.length := Strips.lengths _ _ _ _
  have hm (i : ℕ) (hi : i ∈ ys) : i ≤ W := by
    apply hx
    apply ((byStart X).perm xs).mem_iff.mp
    apply (List.drop_sublist (b*s*s) _).subset
    apply ((byStop X).perm _).mem_iff.mp
    exact (List.drop_sublist (b*s*s) _).subset hi
  exact Checked.one (Strips.program_spec hp
    (show Strips.Valid W (b*s) ys.length zs ys from
      ⟨by omega,hk,hz,hh.nodup_iff.mp hz,fun i hi => hm i (hh.mem_iff.mp hi),hm⟩)) (select_cost hl)

theorem batches_checked (X : Instance ℕ) (b s : ℕ) (hd : xs.Nodup)
    (hW : 2+xs.length+xs.length ≤ W) (hk : b*s ≤ W) (hx : ∀ i ∈ xs, i ≤ W) (ps : List ℚ) :
    Checked (batches X b s W xs ps a ms) (rate W*(ms.length*(xs.length+1))) := by
  induction ms generalizing a with
  | nil => exact Checked.nil _
  | cons m ms ih =>
    let p := fun i => decide (Dispatch.pick X i 1 ps = a)
    have hl := List.length_filter_le p xs
    have hh := strip_checked X b s (hd.filter p) (by omega : 2+(xs.filter p).length+
      (xs.filter p).length ≤ W) hk (fun i hi => hx i (List.mem_filter.mp hi).1)
    have hu := hh.weaken (Nat.mul_le_mul_left _ (Nat.succ_le_succ hl))
    rw [List.length_cons,Nat.succ_mul,add_comm _ (xs.length+1),mul_add]
    exact hu.append (ih (a:=a+1))

theorem paint_checked (hx : Recover.Ranked X l r) (hd : zs.Nodup)
    (ha : 2+ys.length+2*zs.length ≤ W) (hw : Rows.short l r W zs) (hy : ∀ i ∈ ys, c i ≤ W)
    (hv : v.Good R M) (ho : ys.length = v.old) (hz : zs.length = v.residual) (xs : List ℕ) :
    Checked [paint X l r c W xs ys zs] (rate W*v.scans) := by
  refine Checked.one (Rows.extend_spec hx hd ha hw hy xs) ?_
  change Rows.fuel W (Rows.forbidden l r c xs ys).length zs.length ≤ _
  rw [hz]
  apply paint_cost hv
  rw [← ho,Rows.forbidden,List.length_map]
  exact List.length_filter_le _ _

end DSA.RAM.Boxing
