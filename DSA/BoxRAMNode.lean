/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMCalls

@[expose] public section

/-!
# Input bounds for all four subroutines in a recursive visit

Every new residual label belonged to the filtered list of hits.
In a child call, adding these labels to the inherited set cannot
increase the total number of current and inherited labels.
-/
namespace DSA.RAM.Boxing
open Block Box
open Box.Fast (Visit Plan Invariant split run Node capacity rowCount)
open Strips (width narrow two)
variable {n a W k i b s M R d : ℕ} {l r c : ℕ → ℕ} {X : Instance ℕ}
    {xs ys zs : List ℕ} {ms : List ℚ} {A : Finset ℕ} {v : Visit}

structure Fits (l r : ℕ → ℕ) (b s R W : ℕ) (A : Finset ℕ) (xs : List ℕ) : Prop where
  room : 3 + 5*(A.card+xs.length) + 4*R + b*s ≤ W
  nodup : xs.Nodup
  jobs : ∀ i ∈ xs, i ≤ W ∧ l i < W ∧ r i ≤ W
  old : ∀ i ∈ A, l i ≤ W ∧ r i ≤ W

theorem residual_count (hp : Fast.SplitSpec X b s R A c xs (split X b s A c xs)) :
    let p := split X b s A c xs
    p.group.residual.length + p.rest.length ≤ xs.length := by
  let p := split X b s A c xs
  have hh : p.group.residual.length ≤ (xs.filter (hits X p.marks)).length := by
    have := hp.correct.perm.length_eq
    rw [List.length_append] at this
    exact Nat.le.intro this
  have hlen : (xs.filter (hits X p.marks)).length + p.rest.length = xs.length := by
    rw [← List.length_append]
    exact (List.filter_append_perm (hits X p.marks) xs).length_eq
  exact (Nat.add_le_add_right hh _).trans hlen.le

theorem Fits.child (h : Fits l r b s R W A xs)
    (hp : Fast.SplitSpec X b s R A c xs (split X b s A c xs))
    (hy : ys.Sublist (split X b s A c xs).rest) :
    Fits l r b s R W (split X b s A c xs).carry ys := by
  let p := split X b s A c xs
  have hy' : ys.Sublist xs := hy.trans List.filter_sublist
  have h₁ : p.carry.card ≤ A.card + p.group.residual.length :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left (List.toFinset_card_le _) _)
  have h₂ : p.group.residual.length + p.rest.length ≤ xs.length := residual_count hp
  have h₃ : ys.length ≤ p.rest.length := hy.length_le
  refine ⟨?_,h.nodup.sublist hy',fun i hi => h.jobs i (hy'.subset hi),?_⟩
  · have := h.room
    change 3+5*(p.carry.card+ys.length)+4*R+b*s ≤ W
    omega
  · intro i hi
    rcases Finset.mem_union.mp hi with hi|hi
    · exact h.old i hi
    · have hmem := hp.correct.residual_mem (List.mem_toFinset.mp hi)
      have hh := (h.jobs i (List.mem_filter.mp hmem).1).2
      exact ⟨hh.1.le,hh.2⟩

theorem visit_good (hn : 0 < xs.length)
    (hp : Fast.SplitSpec X b s R A c xs (split X b s A c xs)) :
    (visit xs A (split X b s A c xs)).Good R A.card := by
  refine ⟨hn,le_rfl,hp.count,hp.short,?_⟩
  exact (Nat.le_add_right _ _).trans (residual_count hp)

def charge (W : ℕ) (v : Visit) := 5*(rate W*v.scans)

theorem calls_checked (hx : Recover.Ranked X l r) (hb : 0 < b) (hs : 0 < s)
    (hR : R = budget (b*s*s)) (hn : 0 < xs.length)
    (h : Invariant X R A c xs) (hf : Fits l r b s R W A xs) :
    Checked (calls X l r b s W A c xs) (charge W (visit xs A (split X b s A c xs))) := by
  let p := split X b s A c xs
  let ps := Dispatch.priority (levels (b*s*s)) p.marks
  let ys := A.sort
  let zs := p.group.residual
  let v := visit xs A p
  have hp := Fast.split_spec hb hs hR h
  have hv : v.Good R A.card := visit_good hn hp
  have hco : p.marks.length ≤ 1+4*R := hp.count
  have hfit : p.marks.length < 2 ^ levels (b*s*s) := by
    rw [hR] at hco
    exact hco.trans_lt (marks_fit (Nat.mul_pos (Nat.mul_pos hb hs) hs))
  have hl : ps.length = p.marks.length := (Dispatch.priority_perm hfit).length_eq
  have hy : ys.length = A.card := by simp [ys]
  have hset : ys.toFinset = A := by simp [ys]
  have hm : Marks.short l r W xs :=
    fun i hi => ⟨(hf.jobs i hi).2.1.le,(hf.jobs i hi).2.2⟩
  have hm' : Marks.short l r W ys := fun i hi => hf.old i (by simpa [ys] using hi)
  have hd : Dispatch.Ranked W ps := by
    apply Dispatch.ranked_priority _ hfit
    have hmarkers := Dispatch.ranked_markers hx hm hm'
    rw [hset] at hmarkers
    exact hmarkers
  have hw := hf.room
  have h₁ : Checked [discover l r W xs ys] (rate W*v.scans) := by
    refine Checked.one (Marks.program_spec hm hm' hn (by omega)) ?_
    change Marks.fuel W xs.length ys.length ≤ _
    rw [show ys.length = v.old from hy,show xs.length = v.jobs from rfl]
    exact find_cost (W:=W) hv
  have h₂ : Checked [dispatch X l r W ps xs] (rate W*v.scans) := by
    refine Checked.one (Dispatch.program_spec hx hm hd (by omega)) ?_
    change Dispatch.fuel W xs.length ps.length ≤ _
    rw [show ps.length = v.marks from hl,show xs.length = v.jobs from rfl]
    exact dispatch_cost (W:=W) hv
  have h₃ : Checked (batches X b s W xs ps 1 ps) (2*(rate W*v.scans)) := by
    apply (batches_checked (ms:=ps) (a:=1) X b s hf.nodup (by omega : 2+xs.length+xs.length ≤ W)
      (by omega) (fun i hi => (hf.jobs i hi).1) ps).weaken
    have hh : ps.length*(xs.length+1) ≤ 2*v.scans := by
      calc
        _ ≤ (p.marks.length+1)*(2*xs.length) := Nat.mul_le_mul (by omega) (by omega)
        _ = 2*(v.jobs*(v.marks+1)) := by simp only [v,visit];ring
        _ ≤ _ := Nat.mul_le_mul_left _ (scans_le v)
    rw [mul_left_comm 2]
    exact Nat.mul_le_mul_left _ hh
  have h₄ : Checked [paint X l r c W xs ys zs] (rate W*v.scans) := by
    have hz : zs.Nodup :=
      (List.nodup_append.mp (hp.correct.perm.nodup_iff.mpr (hf.nodup.filter _))).1
    have hcount : zs.length ≤ xs.length := hv.2.2.2.2
    have hw' : Rows.short l r W zs := fun i hi =>
      (hf.jobs i (List.mem_filter.mp (hp.correct.residual_mem hi)).1).2
    refine paint_checked (c:=c) (ys:=ys) hx hz (by omega) hw' ?_ hv hy rfl xs
    intro i hi
    have hi' : i ∈ A := by simpa [ys] using hi
    have := h.rows.bound i hi' (X.start i) (X.active_start i)
    have : (here X A (X.start i)).card ≤ A.card := Finset.card_filter_le _ _
    omega
  exact (((h₁.append h₂).append h₃).append h₄).weaken (by change _ ≤ 5*(rate W*v.scans);omega)

end DSA.RAM.Boxing
