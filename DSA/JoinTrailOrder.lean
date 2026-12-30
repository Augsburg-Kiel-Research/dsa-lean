/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinSplitTape
public import DSA.JoinWitness

@[expose] public section

namespace DSA.Join.BatchPair.SplitCode
open Batch Machine Copies

/-! A static enumeration of the steps of the joining plan. Sorting
all queue levels by current height always advances a smallest unfinished
queue. Repeated occurrences of the same queue level are removed. -/

abbrev Job := ℕ × ℚ × ℕ

variable {ι : Type} {q : ℕ} {X : Instance ι} {f : ι → Fin q}
    {e g : Fin q → ℕ} {ts : List Job} {a : Job}

def job (X : Instance ι) (f : ι → Fin q) (i : ι) (d : ℕ) : Job :=
  ((f i).val,X.height i / 2^d,d)

structure Trail (X : Instance ι) (f : ι → Fin q) (e : Fin q → ℕ) (ts : List Job) : Prop where
  uniform : Queue.Compatible X f
  used : ∀ r, 0 < e r → ∃ i, f i = r
  sorted : ts.Pairwise (fun i j => i.2.1 ≤ j.2.1)
  distinct : ts.Nodup
  jobs : ∀ t, t ∈ ts ↔ ∃ i d, 0 < d ∧ d ≤ e (f i) ∧ t = job X f i d

theorem Trail.done (h : Trail X f e []) : e = 0 := by
  ext r
  change e r = 0
  by_contra ht
  have hp := Nat.pos_of_ne_zero ht
  obtain ⟨i,rfl⟩ := h.used _ hp
  exact List.not_mem_nil ((h.jobs _).mpr ⟨i,_,hp,le_rfl,rfl⟩)

theorem Trail.first (h : Trail X f e (a::ts)) :
    ∃ i g, Next X f e g i ∧ a = job X f i (e (f i)) := by
  obtain ⟨i,d,hd,he,rfl⟩ := (h.jobs a).mp List.mem_cons_self
  have hl (j : ι) (hj : 0 < e (f j)) :
      X.height i / 2^d ≤ each X f e j := by
    have hh := (h.jobs _).mpr ⟨j,_,hj,le_rfl,rfl⟩
    rcases List.mem_cons.mp hh with hh|hh
    · exact (congrArg (fun t : Job => t.2.1) hh.symm).le
    · exact (List.pairwise_cons.mp h.sorted).1 _ hh
  have hh : e (f i) ≤ d := by
    have hv := hl i (hd.trans_le he)
    rw [each,div_le_div_iff_of_pos_left (X.pos i) (by positivity) (by positivity),
      pow_le_pow_iff_right₀ (by norm_num : (1:ℚ)<2)] at hv
    exact hv
  obtain rfl := le_antisymm he hh
  refine ⟨i,fun r => if r = f i then e r - 1 else e r,⟨⟨?_,?_⟩,hl⟩,rfl⟩
  · simp [Nat.sub_add_cancel hd]
  · intro j hj
    simp [hj]

theorem Trail.rest (h : Trail X f e (a::ts)) {i : ι} (hs : Next X f e g i)
    (ha : a = job X f i (e (f i))) : Trail X f g ts := by
  have hx := hs.1
  obtain ⟨hn,hnd⟩ := List.nodup_cons.mp h.distinct
  refine ⟨h.uniform,fun r hr => h.used r (hr.trans_le (hx.le _)),
    (List.pairwise_cons.mp h.sorted).2,hnd,?_⟩
  intro t
  constructor
  · intro ht
    obtain ⟨j,d,hd,hj,rfl⟩ := (h.jobs t).mp (List.mem_cons_of_mem _ ht)
    refine ⟨j,d,hd,?_,rfl⟩
    by_cases he : f j = f i
    · have hh := (h.uniform j i he).1
      rw [he] at hj ⊢
      have hh' : d ≠ e (f i) := by
        intro he'
        apply hn
        rw [ha]
        simpa [job,he,he',hh] using ht
      have := hx.drop
      omega
    · exact hj.trans_eq (hx.rest _ he)
  · rintro ⟨j,d,hd,hj,rfl⟩
    have hh := (h.jobs _).mpr ⟨j,d,hd,hj.trans (hx.le _),rfl⟩
    apply (List.mem_cons.mp hh).resolve_left
    rw [ha]
    intro he
    have hv : f j = f i := Fin.ext (congrArg Prod.fst he)
    have hw : d = e (f i) := congrArg (fun t : Job => t.2.2) he
    rw [hv] at hj
    have := hx.drop
    omega

def remaining (ts : List Job) (r : ℕ) :=
  (ts.filter fun t => decide (t.1 = r)).length

theorem Trail.count (h : Trail X f e ts) (r : Fin q) : remaining ts r.val = e r := by
  induction ts generalizing e with
  | nil => rw [h.done];rfl
  | cons a ts ih =>
    obtain ⟨i,g,hs,ha⟩ := h.first
    have hc := ih (h.rest hs ha)
    by_cases hr : r = f i
    · subst r
      rw [remaining,List.filter_cons,ha,hs.1.drop]
      simpa only [remaining,job,decide_true,ite_true,List.length_cons] using congrArg Nat.succ hc
    · rw [remaining,List.filter_cons,ha,hs.1.rest _ hr]
      simpa [remaining,job,Ne.symm (mt Fin.ext hr)] using hc

theorem Trail.length (h : Trail X f e ts) : ts.length = ∑ r, e r := by
  induction ts generalizing e with
  | nil => simp [h.done]
  | cons a ts ih =>
    obtain ⟨i,g,hs,ha⟩ := h.first
    rw [List.length_cons,ih (h.rest hs ha),hs.1.decrease]

end DSA.Join.BatchPair.SplitCode
