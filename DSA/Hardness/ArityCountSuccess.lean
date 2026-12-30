/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityCountValid
public import DSA.Hardness.ArityOrder

@[expose] public section

/-!
# Local order in a nonexceptional window

Remove the cells occupied by continuing pieces. The old head, due
piece, and all division jobs stay in the remaining region, whose
cardinality is determined to within less than one height unit.
-/

namespace DSA.Hardness.Arity.Phase
open Finset
open Spacing.Division (Kind live)
open Spacing.Division.Kind
open Head.Timed (atTime fixed due)

variable {ι : Type} {H r a D t : ℕ} {B : Grid.Band ι H} {blocked source : Finset ℕ}
    (P : Phase B r a D blocked source) {lo hi : ℕ → ℕ} {T : Finset ℕ}

def available (I : Finset ℕ) (i : Stage r) := I \ P.occupied I (fixed i)

private theorem active_fixed (i : Stage r) (lb : 5*i.val ≤ t) (ub : t ≤ 5*(i.val+1)) :
    fixed i ⊆ atTime (iters r+1) t := fun j hj =>
  Head.Timed.mem_atTime.mpr (Head.Timed.fixed_active i j hj t lb ub)

private theorem room (h : P.Tight lo hi T) {x : ℕ} (hx : x ∈ T) (i : Stage r)
    {p : Piece r} (np : p ∉ fixed i)
    (lb : 5*i.val ≤ t) (ub : t ≤ 5*(i.val+1)) (act : p ∈ atTime (iters r+1) t)
    {y : ℕ} (hy : y ∈ Ico (lo x) (hi x) ∩ P.row p) :
    Ico y (y+units p*a) ⊆ P.available (Ico (lo x) (hi x)) i := by
  intro z hz
  refine mem_sdiff.mpr ⟨h.inside_job hx hy hz,?_⟩
  intro bad
  obtain ⟨j,hj,w,hw,l,u⟩ := P.mem_occupied.mp bad
  have := mem_Ico.mp hz
  have ne : p ≠ j := fun e => np (e.symm ▸ hj)
  rcases P.apart t (by omega) p act j (active_fixed i lb ub hj) y (mem_inter.mp hy).2
    w (mem_inter.mp hw).2 (.inr ne) with e | e <;> omega

private theorem available_size (h : P.Tight lo hi T) {x : ℕ} (hx : x ∈ T) (i : Stage r) :
    let I := Ico (lo x) (hi x)
    (P.available I i).card < (21*r-loadUnits (P.multiplicity I) (fixed i)+1)*a := by
  intro I
  have width : I.card < (21*r)*a+a := by
    have := h.high x hx
    have := h.low x hx
    simp only [I,Nat.card_Ico]
    omega
  rw [available,card_sdiff_of_subset (h.occupied_sub hx _),
    P.area _ (t := 5*i.val) (by omega) (active_fixed i le_rfl (by omega)),
    Nat.add_mul,Nat.sub_mul,one_mul]
  dsimp only [I] at width ⊢
  have pos : 0 < a := by have := h.low x hx; have := h.high x hx; omega
  omega

private theorem live_some (k : Kind) : ∃ z, k ∈ live z := by cases k <;> decide

theorem success (ha : 0 < a) (h : P.Tight lo hi T) (i : Stage r) (x : ℕ)
    (hg : x ∈ (P.census lo hi T).good a i) : P.Success lo hi i x := by
  obtain ⟨hp,one,merge⟩ := mem_filter.mp hg
  have hx := P.passing_sub i hp
  let I := Ico (lo x) (hi x)
  let F := loadUnits (P.multiplicity I) (fixed i)
  let A (k : Kind) := I ∩ P.row (part i k)
  let W := I ∩ P.row (due i)
  let S := P.available I i
  change P.multiplicity I (current i) = 1 at one
  change (A .parent).card = 1 at merge
  have hW : F+22+(41+bonus i)*W.card = 21*r := by
    have e : loadUnits (P.multiplicity I) (atTime (iters r+1) (5*i.val)) = 21*r :=
      P.staged h hp 0
    rw [load_before,one,Nat.mul_one] at e
    exact e
  have hm (z : Fin 5) : F + (∑ k ∈ live z, size i k * (A k).card) = 21*r := by
    have e := P.staged h hp ⟨1+z.val,by omega⟩
    rw [show 5*i.val+(⟨1+z.val,by omega⟩ : Fin 6).val = 5*i.val+1+z.val by
      exact (Nat.add_assoc _ _ _).symm,load_during] at e
    exact e
  obtain ⟨y,ey⟩ := card_eq_one.mp one
  have hy : Ico y (y+22*a) ⊆ S := by
    rw [← current_size i]
    exact P.room h hx i (Head.Timed.current_not_mem i) (t := 5*i.val) le_rfl (by omega)
      (by rw [Head.Timed.before]; exact mem_insert_self _ _)
      (show y ∈ I ∩ P.row (current i) by rw [ey]; simp)
  have hw (w) (m : w ∈ W) : Ico w (w+(41+bonus i)*a) ⊆ S :=
    P.room h hx i (Head.Timed.due_not_mem i) (t := 5*i.val) le_rfl (by omega)
      (by rw [Head.Timed.before]; exact mem_insert_of_mem (mem_insert_self _ _)) m
  have ha' (k : Kind) (p) (m : p ∈ A k) : Ico p (p+size i k*a) ⊆ S := by
    obtain ⟨z,hz⟩ := live_some k
    exact P.room h hx i (Head.Timed.job_not_mem i k) (t := 5*i.val+1+z.val) (by omega)
      (by omega) (Head.Timed.mem_atTime.mpr (Head.Timed.job_active i k z hz)) m
  have hd (z : Fin 5) (k) (hk : k ∈ live z) (j) (hj : j ∈ live z) (ne : k ≠ j)
      (p) (hp : p ∈ A k) (q) (hq : q ∈ A j) :
      Spacing.Separate p (size i k*a) q (size i j*a) := by
    have act (u : Kind) (hu : u ∈ live z) :
        part i u ∈ atTime (iters r+1) (5*i.val+1+z.val) :=
      Head.Timed.mem_atTime.mpr (Head.Timed.job_active i u z hu)
    exact P.apart _ (by omega) _ (act k hk) _ (act j hj) p (mem_inter.mp hp).2 q
      (mem_inter.mp hq).2 (.inr (by simpa [part,Head.Timed.job] using ne))
  obtain ⟨l,u,w,p,_,ep,free,_,bounds,_,blocks,order⟩ :=
    ordered i ha (P.available_size h hx i) hW hm merge hy hw ha' hd
  have within : Ico l u ⊆ I := free.trans sdiff_subset
  have hl := mem_Ico.mp (within (mem_Ico.mpr (show l ≤ l ∧ l < u by omega)))
  have hu := mem_Ico.mp (within (mem_Ico.mpr (show l ≤ u-1 ∧ u-1 < u by omega)))
  have mem (k : Kind) : p k ∈ Ico l u := by
    have := blocks k
    have pos : 0 < size i k*a :=
      Nat.mul_pos (by cases k <;> simp [size]) ha
    exact mem_Ico.mpr (by omega)
  refine ⟨l,u,y,p first,p last,p second,hl.1,by omega,?_,ey,ep first,ep last,ep second,
    mem_Ico.mpr (by omega),mem _,mem _,mem _,?_⟩
  · intro j hj z hz
    by_contra! e
    have inside : z ∈ Ico l u := mem_Ico.mpr (by omega)
    have pos : 0 < units j*a := Nat.mul_pos (lt_of_lt_of_le (by decide : 0 < 9) (sizes j).1) ha
    exact (mem_sdiff.mp (free inside)).2 (P.mem_occupied.mpr
      ⟨j,hj,z,mem_inter.mpr ⟨within inside,hz⟩,le_rfl,by omega⟩)
  · rw [Nat.add_mul] at order
    omega

end DSA.Hardness.Arity.Phase
