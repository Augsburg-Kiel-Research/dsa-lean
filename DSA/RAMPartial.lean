/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMSwap

@[expose] public section

namespace DSA.RAM.Sorting
open Block Network
open scoped DSA.RAM.Block

variable {I : Input} {s t : Store} {n i j l L : ℕ} {v : Key}

variable {a h d : ℕ} {x y : Table}

/-- The first a possible left addresses have been processed.
Positions in a completed pair are protected. Untouched positions
still have the value they had on entry to the pass. -/
structure Partial (v : Key) (n h d a : ℕ) (x y : Table) : Prop where
  done : ∀ i < a, Left h d i → (y i,y (i+d)) = chosen v h d (x i) (x (i+d))
  same : ∀ i < n, (i < a → ¬Left h d i) → (∀ j < a, j+d = i → ¬Left h d j) → y i = x i

theorem Partial.start (v : Key) (x : Table) (n h d : ℕ) : Partial v n h d 0 x x :=
  ⟨by simp,fun _ _ _ _ => rfl⟩

theorem Partial.finish (hp : Partial v n h d n x y) : Stage v n h d x y :=
  ⟨hp.done,fun i hi hn ht => hp.same i hi (fun _ => hn) (fun j _ => ht j)⟩

theorem Partial.skip (hp : Partial v n h d a x y) (ha : ¬ Left h d a) :
    Partial v n h d (a+1) x y := by
  constructor
  · intro i hi hx
    apply hp.done _ _ hx
    exact lt_of_le_of_ne (Nat.le_of_lt_succ hi) (fun he => ha (he ▸ hx))
  · exact fun i hi hu hv => hp.same i hi (fun hm => hu (by omega)) (fun j hj => hv j (by omega))

theorem Partial.before (hp : Partial v n h d a x y) (hd : 0 < d) (ha : Left h d a)
    (hn : a+d < n) : y a = x a ∧ y (a+d) = x (a+d) := by
  constructor
  · apply hp.same a (by omega) (by simp)
    intro j _ hj he
    exact he.next hd (by rwa [hj])
  · apply hp.same (a+d) hn (by omega)
    intro j hj he
    omega

def replace (x : Table) (a b : ℕ) (w : ℕ × ℕ) :=
  Function.update (Function.update x a w.1) b w.2

theorem Partial.after (hp : Partial v n h d a x y) (hd : 0 < d) (ha : Left h d a) :
    Partial v n h d (a+1) x (replace y a (a+d) (chosen v h d (x a) (x (a+d)))) := by
  constructor
  · intro i hi hl
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
    · simp [replace,Function.update,hd.ne']
    have hn : i+d ≠ a := fun e => hl.next hd (by rwa [e])
    simpa [replace,Function.update,hi.ne,hn,show i ≠ a+d by omega] using hp.done i hi hl
  · intro i hi hu hv
    have hu' : i ≠ a := fun he => hu (by omega) (by rwa [he])
    have hv' : i ≠ a+d := fun he => hv a (by omega) he.symm ha
    simpa [replace,Function.update,hu',hv'] using hp.same i hi
      (fun he => hu (by omega)) (fun j hj => hv j (by omega))

theorem chosen_pair (v : Key) (h d i j : ℕ) :
    chosen v h d i j = (i,j) ∨ chosen v h d i j = (j,i) := by
  unfold chosen Network.cmp
  split_ifs <;> simp

theorem Partial.valid (hp : Partial v n h d a x y) (ha : a ≤ n)
    (hs : 2*h ∣ n) (hd : 0 < d) (hx : TableOK x n) : TableOK y n := by
  intro i hi
  have he (j : ℕ) (hj : j < a) (hl : Left h d j) : y j < n ∧ y (j+d) < n := by
    have hn := hl.bound hd hs (hj.trans_le ha)
    have hh := hp.done j hj hl
    rcases chosen_pair v h d (x j) (x (j+d)) with he|he <;>
      rw [he] at hh <;> rw [(Prod.mk.inj hh).1,(Prod.mk.inj hh).2] <;>
      constructor <;> apply hx <;> omega
  by_cases hu : i < a → ¬Left h d i
  · by_cases hv : ∀ j < a, j+d = i → ¬Left h d j
    · rw [hp.same i hi hu hv]
      exact hx _ hi
    push Not at hv
    obtain ⟨j,hj,rfl,hl⟩ := hv
    exact (he j hj hl).2
  push Not at hu
  exact (he i hu.1 hu.2).1

theorem Holds.update (hs : Holds s y n) (a b : ℕ) (w : ℕ × ℕ)
    (hm : t.mem = (pair s a b w).mem) :
    Holds t (replace y a b w) n := by
  intro i hi
  rw [hm]
  by_cases hb : i = b
  · subst i; simp [pair,Frame.write,replace]
  simp only [pair,Frame.write,replace,Function.update_of_ne hb]
  by_cases ha : i = a
  · subst i; simp
  rw [Function.update_of_ne ha,Function.update_of_ne ha,hs i hi]

end DSA.RAM.Sorting
