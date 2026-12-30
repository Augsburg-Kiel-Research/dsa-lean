/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMComponents
public import DSA.BoxColumn

@[expose] public section

/-!
# Sweep of the final unit-height intervals

Events at even indices are arrivals. The key has the opposite parity,
so all departures at a tick precede all arrivals at that tick.
A new color is created only on an empty stack. At that instant the
intervals in the active set witness the *entire* number of colors.
-/
namespace DSA.RAM.UnitHeap.Multi.Events
open Box

variable {X : Instance ℕ} {l r row : ℕ → ℕ} {n i j e k : ℕ}
    {done : ℕ → Prop} {live : Finset ℕ} {free : List ℕ}

def key (l r : ℕ → ℕ) (e : ℕ) :=
  if e % 2 < 1 then 2*l (e / 2)+1 else 2*r (e / 2)

@[simp] theorem arrival (l r : ℕ → ℕ) (i : ℕ) : key l r (2*i) = 2*l i+1 := by
  simp [key,show 2*i%2 = 0 by omega]

@[simp] theorem departure (l r : ℕ → ℕ) (i : ℕ) : key l r (2*i+1) = 2*r i := by
  simp [key,show (2*i+1)%2 = 1 by omega,show (2*i+1)/2 = i by omega]

def mark (done : ℕ → Prop) (e : ℕ) := fun j => done j ∨ j = e

structure Turn (l r : ℕ → ℕ) (n : ℕ) (done : ℕ → Prop) (e : ℕ) : Prop where
  bound : e < 2*n
  fresh : ¬ done e
  before : ∀ a, done a → key l r a ≤ key l r e
  after : ∀ a, a < 2*n → ¬ done a → key l r e ≤ key l r a

theorem Turn.valid (h : Turn l r n done (2*i)) (hr : Recover.Ranked X l r)
    (hj : done (2*j)) (hn : j < n) (ha : ¬ done (2*j+1)) :
    X.Active j (X.start i) := by
  have hw := h.before _ hj
  have ht := h.after _ (by omega) ha
  simp only [arrival,departure] at hw ht
  rw [Instance.Active,hr.start,hr.start,hr.stop]
  exact ⟨by exact_mod_cast (show l j ≤ l i by omega),
    by exact_mod_cast (show l i < r j by omega)⟩

theorem Turn.unfinished (h : Turn l r n done (2*i)) (hr : Recover.Ranked X l r)
    (hm : X.Meet i j) : ¬ done (2*j+1) := by
  intro hj
  have hw := h.before _ hj
  simp only [departure,arrival] at hw
  have ht := hm.1
  rw [hr.start,hr.stop] at ht
  have : l i < r j := by exact_mod_cast ht
  omega

theorem Turn.started (h : Turn l r n done (2*i+1)) (hr : Recover.Ranked X l r) :
    done (2*i) := by
  by_contra he
  have hw := h.after _ (by have := h.bound;omega) he
  simp only [departure,arrival] at hw
  have ht := X.valid i
  rw [hr.start,hr.stop] at ht
  have : l i < r i := by exact_mod_cast ht
  omega

structure Record (X : Instance ℕ) (n : ℕ) (done : ℕ → Prop) (row : ℕ → ℕ)
    (live : Finset ℕ) (free : List ℕ) (k : ℕ) : Prop where
  jobs : ∀ i, done (2*i) → i < n ∧ row i < k
  sep : ∀ i, done (2*i) → ∀ j, done (2*j) → i ≠ j → X.Meet i j → row i ≠ row j
  present : ∀ i, i ∈ live ↔ done (2*i) ∧ ¬ done (2*i+1)
  unused : ∀ x ∈ free, x < k ∧ ∀ i ∈ live, row i ≠ x
  unique : free.Nodup
  total : live.card + free.length = k
  peak : ∃ t, k ≤ units (active X t) (List.range n)

theorem initial (X : Instance ℕ) (n : ℕ) :
    Record X n (fun _ => False) (fun _ => 0) ∅ [] 0 :=
  ⟨by simp,by simp,by simp,by simp,by simp,by simp,⟨0,Nat.zero_le _⟩⟩

theorem Record.bound (h : Record X n done row live free k) : k ≤ n := by
  obtain ⟨t,ht⟩ := h.peak
  exact ht.trans ((List.length_filter_le _ _).trans_eq List.length_range)

theorem Record.witness (h : Record X n done row live free k)
    (ht : Turn l r n done (2*i)) (hr : Recover.Ranked X l r) :
    live.card + 1 ≤ units (active X (X.start i)) (List.range n) := by
  have hi : i ∉ live := fun hi => ht.fresh ((h.present i).mp hi).1
  have hs : insert i live ⊆ ((List.range n).filter (active X (X.start i))).toFinset := by
    intro j hj
    rw [List.mem_toFinset,List.mem_filter,List.mem_range]
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨by have := ht.bound;omega,decide_eq_true (X.active_start _)⟩
    obtain ⟨hj,ha⟩ := (h.present j).mp hj
    have hu := (h.jobs j hj).1
    exact ⟨hu,decide_eq_true (ht.valid hr hj hu ha)⟩
  rw [← Finset.card_insert_of_notMem hi]
  exact (Finset.card_le_card hs).trans (List.toFinset_card_le _)

theorem Record.assign (h : Record X n done row live free k)
    (ht : Turn l r n done (2*i)) (hr : Recover.Ranked X l r) {x u : ℕ} {fs : List ℕ}
    (hu : k ≤ u) (hx : x < u) (ha : ∀ j ∈ live, row j ≠ x)
    (hn : x ∉ fs) (hf : fs.Sublist free) (he : live.card+1+fs.length = u)
    (hp : ∃ t, u ≤ units (active X t) (List.range n)) :
    Record X n (mark done (2*i)) (Function.update row i x) (insert i live) fs u := by
  have hi : i ∉ live := fun hi => ht.fresh ((h.present i).mp hi).1
  have diff (j : ℕ) (hj : done (2*j)) : j ≠ i := fun e => ht.fresh (e ▸ hj)
  have old (j : ℕ) (hj : done (2*j)) :
      Function.update row i x j = row j := Function.update_of_ne (diff j hj) _ _
  have avoid (j : ℕ) (hj : done (2*j)) (hm : X.Meet i j) :
      row j ≠ x := ha j ((h.present j).mpr ⟨hj,ht.unfinished hr hm⟩)
  refine ⟨?_,?_,?_,?_,h.unique.sublist hf,?_,hp⟩
  · intro j hj
    rcases hj with hj|hj
    · rw [old j hj]
      exact ⟨(h.jobs j hj).1,(h.jobs j hj).2.trans_le hu⟩
    have : j = i := by omega
    subst j
    rw [Function.update_self]
    exact ⟨by have := ht.bound;omega,hx⟩
  · intro a ha' b hb' hab hm
    rcases ha' with ha'|ha' <;> rcases hb' with hb'|hb'
    · rw [old a ha',old b hb']
      exact h.sep _ ha' _ hb' hab hm
    · have : b = i := by omega
      subst b
      rw [old a ha',Function.update_self]
      exact avoid _ ha' (X.meet_symm hm)
    · have : a = i := by omega
      subst a
      rw [old b hb',Function.update_self]
      exact (avoid _ hb' hm).symm
    · omega
  · intro j
    rw [Finset.mem_insert,h.present]
    unfold mark
    by_cases hj : j = i
    · subst j
      simp [ht.unfinished hr (X.meet_of_active (X.active_start i) (X.active_start i))]
    · simp [hj,show 2*j ≠ 2*i by omega,show 2*j+1 ≠ 2*i by omega]
  · intro y hy
    obtain ⟨hy',hd⟩ := h.unused _ (hf.subset hy)
    refine ⟨hy'.trans_le hu,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [Function.update_self]
      exact fun he => hn (he.symm ▸ hy)
    rw [old _ ((h.present _).mp hj).1]
    exact hd _ hj
  · rw [Finset.card_insert_of_notMem hi,he]

theorem Record.create (h : Record X n done row live [] k)
    (ht : Turn l r n done (2*i)) (hr : Recover.Ranked X l r) :
    Record X n (mark done (2*i)) (Function.update row i k) (insert i live) [] (k+1) := by
  have he : live.card = k := by simpa using h.total
  exact h.assign ht hr (by omega) (by omega)
    (fun j hj => (h.jobs _ ((h.present _).mp hj).1).2.ne) (by simp) (List.Sublist.refl _)
    (by simp [he]) ⟨X.start i,by rw [← he];exact h.witness ht hr⟩

theorem Record.pop {x : ℕ} (h : Record X n done row live (x::free) k)
    (ht : Turn l r n done (2*i)) (hr : Recover.Ranked X l r) :
    Record X n (mark done (2*i)) (Function.update row i x) (insert i live) free k := by
  obtain ⟨hx,hx'⟩ := h.unused x (by simp)
  have := h.total
  rw [List.length_cons] at this
  exact h.assign ht hr le_rfl hx hx' (List.nodup_cons.mp h.unique).1
    (List.sublist_cons_of_sublist _ (List.Sublist.refl _)) (by omega) h.peak

theorem Record.push (h : Record X n done row live free k)
    (ht : Turn l r n done (2*i+1)) (hr : Recover.Ranked X l r) :
    Record X n (mark done (2*i+1)) row (live.erase i) (row i::free) k := by
  have hi := ht.started hr
  have hm := (h.present i).mpr ⟨hi,ht.fresh⟩
  have old (j : ℕ) (hj : mark done (2*i+1) (2*j)) : done (2*j) := hj.resolve_right (by omega)
  refine ⟨fun j hj => h.jobs _ (old j hj),
    fun a ha b hb => h.sep a (old _ ha) b (old _ hb),?_,?_,?_,?_,h.peak⟩
  · intro j
    rw [Finset.mem_erase,h.present]
    unfold mark
    by_cases hj : j = i
    · subst j;simp
    · simp [hj,show 2*j ≠ 2*i+1 by omega]
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · refine ⟨(h.jobs _ hi).2,?_⟩
      intro j hj
      obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
      obtain ⟨hj,ha⟩ := (h.present _).mp hj
      refine h.sep _ hj _ hi hne ?_
      have hw := ht.before _ hj
      have hz := ht.after _ (by have := (h.jobs _ hj).1;omega) ha
      simp only [arrival,departure] at hw hz
      have hv := X.valid i
      rw [hr.start,hr.stop] at hv
      have : l i < r i := by exact_mod_cast hv
      rw [Instance.Meet,hr.start,hr.start,hr.stop,hr.stop]
      exact ⟨by exact_mod_cast (show l j < r i by omega),
        by exact_mod_cast (show l i < r j by omega)⟩
    obtain ⟨hb,hd⟩ := h.unused _ hx
    exact ⟨hb,fun _ hj => hd _ (Finset.mem_erase.mp hj).2⟩
  · exact List.nodup_cons.mpr ⟨fun he => (h.unused _ he).2 i hm rfl,h.unique⟩
  · have := Finset.card_erase_add_one hm
    have := h.total
    rw [List.length_cons]
    omega

end DSA.RAM.UnitHeap.Multi.Events
