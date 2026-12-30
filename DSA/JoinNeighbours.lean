/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinLanes

@[expose] public section

/-!
# Neighboring positions give a matching upper bound

In a block, at each fixed departure position, pair consecutive
positions in the arrival phase. At most one such pair can be
half occupied at a time for any fixed scale and departure digit.
-/

namespace DSA.Join.Phases.Blocks
open Finset
open scoped Classical

variable {h : ℕ}

abbrev Place (k : Scale h) := Fin (q k) × Fin (d k) × Fin (2*q k) × Digit k
abbrev Lane (h : ℕ) := Σ k : Scale h, Place k

def lane (i : Job h) : Lane h :=
  ⟨i.1,i.2.1,i.2.2.1.1,⟨i.2.2.1.2.val/2, by have := i.2.2.1.2.isLt; omega⟩,i.2.2.2⟩

def job (e : Fin 2) (u : Lane h) : Job h :=
  ⟨u.1,u.2.1,(u.2.2.1,⟨2*u.2.2.2.1.val+e.val,by have := u.2.2.2.1.isLt; omega⟩),u.2.2.2.2⟩

theorem lane_job (e : Fin 2) (u : Lane h) : lane (job e u) = u := by
  rcases u with ⟨k,a,c,x,y⟩
  simp [job,lane,Fin.ext_iff]
  omega

theorem injective (e : Fin 2) : Function.Injective (job (h := h) e) :=
  Function.LeftInverse.injective (lane_job e)

theorem disjoint (u v : Lane h) : job 0 u ≠ job 1 v := by
  intro he
  have hh := congrArg (fun i : Job h => i.2.2.1.2.val) he
  simp [job] at hh
  omega

theorem covers (i : Job h) : i = job 0 (lane i) ∨ i = job 1 (lane i) := by
  rcases i with ⟨k,a,⟨c,x⟩,y⟩
  simp [job,lane,Fin.ext_iff]
  omega

theorem end_eq (u : Lane h) : (table h).stop (job 0 u) = (table h).stop (job 1 u) := rfl

theorem enter_eq (u : Lane h) :
    (table h).enter (job 0 u) = (table h).enter (job 1 u) := rfl

theorem start_step (u : Lane h) :
    (table h).start (job 1 u) = (table h).start (job 0 u) + d u.1 := by
  unfold Schedule.start
  rw [← enter_eq]
  have he : (table h).x (job 1 u) = (table h).x (job 0 u) + d u.1 := by
    change d u.1 * (2*u.2.2.2.1.val+1) = d u.1 * (2*u.2.2.2.1.val+0) + _
    rw [add_zero,Nat.mul_succ]
  rw [he]
  omega

def Half (u : Lane h) (s : ℕ) :=
  (table h).start (job 0 u) ≤ s ∧ s < (table h).start (job 1 u)

instance (u : Lane h) (s : ℕ) : Decidable (Half u s) := by unfold Half; infer_instance

theorem same_first {u v : Lane h} {s : ℕ} (hu : Half u s) (hv : Half v s) :
    first (job 0 u) = first (job 0 v) := by
  have le (i j : Lane h) (hi : Half i s) (hj : Half j s) :
      first (job 0 i) ≤ first (job 0 j) := by
    by_contra! hlt
    have he : (table h).enter (job 1 j)+1 ≤ (table h).enter (job 0 i) := by
      rw [← enter_eq]
      change 2*first (job 0 j)+1+1 ≤ 2*first (job 0 i)+1
      omega
    exact hj.2.not_ge ((((table h).start_le _).trans (Nat.mul_le_mul_right _ he)).trans
      (((table h).start_gt _).le.trans hi.1))
  exact le_antisymm (le _ _ hu hv) (le _ _ hv hu)

theorem close_starts {k : Scale h} (u v : Place k) {s : ℕ}
    (hu : Half ⟨k,u⟩ s) (hv : Half ⟨k,v⟩ s) : u.2.2.1.val ≤ v.2.2.1.val := by
  have he : (table h).enter (job 0 ⟨k,u⟩) = (table h).enter (job 0 ⟨k,v⟩) := by
    change 2*first (job 0 ⟨k,u⟩)+1 = 2*first (job 0 ⟨k,v⟩)+1
    rw [same_first hu hv]
  have hl := hu.1.trans_lt hv.2
  rw [start_step,Schedule.start,Schedule.start,he] at hl
  dsimp only at hl
  have hd : (table h).x (job 0 ⟨k,u⟩) < (table h).x (job 0 ⟨k,v⟩) + d k := by omega
  have hh := close_mul (d := d k) (a := 2*u.2.2.1.val) (b := 2*v.2.2.1.val) hd
  omega

theorem few_half (h s : ℕ) : (univ.filter (fun u : Lane h => Half u s)).card ≤
    (h+1)*size h := by
  let f : Lane h → (Σ k : Scale h, Digit k) := fun i => ⟨i.1,i.2.2.2.2⟩
  have hi : Set.InjOn f (↑(univ.filter (fun u : Lane h => Half u s)) : Set (Lane h)) := by
    rintro ⟨k,u⟩ hu ⟨l,v⟩ hv he
    change (Sigma.mk k u.2.2.2 : Σ k : Scale h, Digit k) = Sigma.mk l v.2.2.2 at he
    obtain ⟨rfl,hh⟩ := Sigma.mk.inj he
    have ha := (mem_filter.mp hu).2
    have hb := (mem_filter.mp hv).2
    have hf := same_first ha hb
    have hc : u.1 = v.1 := same_block (job 0 ⟨k,u⟩).2 (job 0 ⟨k,v⟩).2 hf
    have hd : u.2.2.1 = v.2.2.1 := Fin.ext
      (le_antisymm (close_starts _ _ ha hb) (close_starts _ _ hb ha))
    simp only [first,base,job,hc,Nat.add_right_inj] at hf
    rw [show u = v from Prod.ext hc (Prod.ext (Fin.ext hf) (Prod.ext hd (eq_of_heq hh)))]
  have hm := card_le_card_of_injOn f (fun i _ => mem_univ _) hi
  rw [card_univ,Fintype.card_sigma] at hm
  simpa [size_eq] using hm

noncomputable def lanes (h : ℕ) : (table h).Lanes (Lane h) ((h+1)*size h) where
  first := job 0
  last := job 1
  lane := lane
  left := injective _
  right := injective _
  disjoint := disjoint
  covers := covers
  order i := by rw [start_step]; omega
  ends := end_eq
  gap := few_half h

theorem even_grid_upper (h : ℕ) :
    (table h).EvenPlacement (((table h).peak + (h+1)*size h : ℕ) : ℝ) :=
  (lanes h).placement

end DSA.Join.Phases.Blocks
