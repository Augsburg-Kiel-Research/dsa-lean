/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMFibers

@[expose] public section

namespace DSA.RAM.Grouping.Cohort
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v r d x : ℕ} {P Q : ℕ → Prop} {ys zs : List ι} {f : ι → ℕ}


def numbers (gs : List (List ι)) (r : ℕ) :=
  match gs with
  | [] => []
  | g::gs => List.replicate g.length r ++ numbers gs (r+1)

structure Out (ι : Type) where
  rs : List ι
  names : List ι
  ids : List ℕ
  count : ℕ
  prev : ℕ

def blank (ι : Type) : Out ι := ⟨[],[],[],0,0⟩

def advance (o : Out ι) (k : ℕ) := if o.prev = k then o.count else o.count+1

def addOne (o : Out ι) (i : ι) (k : ℕ) : Out ι :=
  if k = 0 then {o with rs := o.rs++[i]}
  else ⟨o.rs,o.names++[i],o.ids++[advance o k - 1],advance o k,k⟩

structure Sound (o : Out ι) (j : ℕ) : Prop where
  size : o.rs.length + o.names.length = j
  ids : o.ids.length = o.names.length
  count : o.count ≤ o.names.length
  prev : o.count = 0 → o.prev = 0

variable {o : Out ι} {a : ι}

theorem Sound.next (h : Sound o j) (i : ι) (k : ℕ) :
    Sound (addOne o i k) (j+1) := by
  obtain ⟨hh,hj,hc,hp⟩ := h
  by_cases hk : k = 0
  · simp only [addOne,ite_eq_left hk]
    exact ⟨by simp;omega,hj,hc,hp⟩
  simp only [addOne,ite_eq_right hk]
  constructor <;> simp [advance] <;> (try split) <;> omega

variable [DecidableEq ι]

def render (D : Data ι B) (o : Out ι) (ys : List ι) :=
  ys.foldl (fun u i => addOne u i (finalKey D i)) o

theorem render_append (D : Data ι B) (o : Out ι) (ys zs : List ι) :
    render D o (ys ++ zs) = render D (render D o ys) zs := List.foldl_append

theorem render_sound (D : Data ι B) (ys : List ι) :
    Sound (render D (blank ι) ys) ys.length := by
  induction ys using List.reverseRecOn with
  | nil => exact ⟨rfl,rfl,le_refl _,fun _ => rfl⟩
  | append_singleton ys i ih =>
    rw [render_append,List.length_append,List.length_singleton]
    exact ih.next i _

theorem render_residual (D : Data ι B) (o : Out ι)
    (hy : ∀ i ∈ ys, finalKey D i = 0) : render D o ys = {o with rs := o.rs++ys} := by
  induction ys generalizing o with
  | nil => simp [render]
  | cons i ys ih =>
    change render D (addOne o i (finalKey D i)) ys = _
    rw [ih _ (fun j hj => hy _ (List.mem_cons_of_mem _ hj))]
    simp [addOne,hy i List.mem_cons_self]

theorem render_rest (D : Data ι B) (o : Out ι) (hk : k ≠ 0) (ho : o.prev = k)
    (hy : ∀ i ∈ ys, finalKey D i = k) :
    render D o ys = {o with names := o.names++ys, ids := o.ids ++ List.replicate ys.length (o.count-1)} := by
  induction ys generalizing o with
  | nil => simp [render]
  | cons i ys ih =>
    change render D (addOne o i (finalKey D i)) ys = _
    rw [ih _ (by simp [addOne,hy i List.mem_cons_self,hk])
      (fun j hj => hy _ (List.mem_cons_of_mem _ hj))]
    simp [addOne,advance,hy i List.mem_cons_self,hk,ho,List.replicate_succ]

theorem render_fiber (D : Data ι B) (o : Out ι) (hk : k ≠ 0) (ho : o.prev ≠ k)
    (hn : ys ≠ []) (hy : ∀ i ∈ ys, finalKey D i = k) :
    render D o ys = ⟨o.rs,o.names++ys,o.ids ++ List.replicate ys.length o.count,o.count+1,k⟩ := by
  cases ys with
  | nil => contradiction
  | cons i ys =>
    change render D (addOne o i (finalKey D i)) ys = _
    rw [render_rest D _ hk (by simp [addOne,hy i List.mem_cons_self,hk])
      (fun j hj => hy _ (List.mem_cons_of_mem _ hj))]
    simp [addOne,advance,hy i List.mem_cons_self,hk,ho,List.replicate_succ]

theorem render_groups (D : Data ι B) (o : Out ι) (ks : List Cell)
    (hc : ∀ k ∈ ks, k ∈ cells D)
    (hs : ks.Pairwise (fun i j => priority D i < priority D j))
    (hl : ∀ k ∈ ks, o.prev < priority D k) :
    let gs := ks.map (fiber D)
    ∃ p, render D o gs.flatten =
      ⟨o.rs,o.names++gs.flatten,o.ids ++ numbers gs o.count,o.count+gs.length,p⟩ := by
  induction ks generalizing o with
  | nil => exact ⟨o.prev,by simp [render,numbers]⟩
  | cons i ks ih =>
    obtain ⟨hi,hs⟩ := List.pairwise_cons.mp hs
    have hh := hc i List.mem_cons_self
    simp only [List.map_cons,List.flatten_cons]
    rw [render_append,render_fiber D _ (priority_pos hh).ne'
      (hl i List.mem_cons_self).ne (fiber_ne hh) (fun _ hx => fiber_key hx)]
    obtain ⟨p,hp⟩ := ih ⟨o.rs,o.names++fiber D i,o.ids++List.replicate (fiber D i).length o.count,o.count+1, priority D i⟩ (fun k hk => hc _ (List.mem_cons_of_mem i hk)) hs hi
    refine ⟨p,?_⟩
    rw [hp]
    simp [numbers,Nat.add_assoc,Nat.add_comm 1]

theorem render_stream (D : Data ι B)
    (hs : (cells D).Pairwise (fun i j => priority D i < priority D j)) :
    ∃ p, render D (blank ι) (stream D) =
      ⟨residuals D,(groups D).flatten,numbers (groups D) 0,(groups D).length,p⟩ := by
  rw [stream,render_append,render_residual D _ (fun _ hx => residual_key hx)]
  obtain ⟨p,hp⟩ := render_groups D {blank ι with rs := [] ++ residuals D}
    (cells D) (fun _ h => h) hs (fun _ h => priority_pos h)
  exact ⟨p,by simpa [groups,blank] using hp⟩

end DSA.RAM.Grouping.Cohort
