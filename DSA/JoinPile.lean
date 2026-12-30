/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinRowMask

@[expose] public section

/-!
# A stack of integral blocks and its active mask

Each block contributes one bit per unit. Even blocks contribute
no discrepancies when aligned, and odd blocks leave exactly one
bit to compare with the next odd block.
-/

namespace DSA.Join.Matchings
open scoped Classical

variable {α : Type} (d : α → ℕ) (t : α → Bool)

def size (s : List α) := (s.map d).sum

noncomputable def pos (x : α) : List α → ℕ
  | [] => 0
  | i::s => if x = i then 0 else d i + pos x s

def stream (s : List α) := s.flatMap fun i => List.replicate (d i) (t i)

@[simp] theorem size_cons (i : α) (s : List α) : size d (i::s) = d i + size d s := by
  simp [size]

@[simp] theorem stream_cons (i : α) (s : List α) :
    stream d t (i::s) = List.replicate (d i) (t i) ++ stream d t s := rfl

@[simp] theorem stream_length (s : List α) : (stream d t s).length = size d s := by
  induction s with
  | nil => rfl
  | cons i s ih => simp [ih]

theorem stream_count (s : List α) :
    (stream d t s).count true = (s.map fun i => if t i then d i else 0).sum := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    cases h : t i <;> simp [h,ih]
    exact List.count_eq_zero_of_not_mem (by simp)

theorem top {s : List α} {i} (hi : i ∈ s) : pos d i s + d i ≤ size d s := by
  induction s with
  | nil => contradiction
  | cons j s ih =>
    rw [size_cons,pos]
    split
    · next he => subst j; omega
    · next hn =>
      have := ih ((List.mem_cons.mp hi).resolve_left hn)
      omega

theorem separate {s : List α} {i j} (hi : i ∈ s) (hj : j ∈ s) (hn : i ≠ j) :
    pos d i s + d i ≤ pos d j s ∨ pos d j s + d j ≤ pos d i s := by
  induction s with
  | nil => contradiction
  | cons k s ih =>
    rw [pos,pos]
    split
    · next he => subst k; rw [ite_eq_right hn.symm]; left; omega
    · next hu =>
      split
      · next he => subst k; right; omega
      · next hv =>
        have := ih ((List.mem_cons.mp hi).resolve_left hu) ((List.mem_cons.mp hj).resolve_left hv)
        omega

theorem covered {s : List α} {i} (hi : i ∈ s) (ht : t i = true)
    (j : ℕ) (hl : pos d i s ≤ j) (hu : j < pos d i s + d i) :
    (stream d t s)[j]? = some true := by
  induction s generalizing j with
  | nil => contradiction
  | cons k s ih =>
    rw [pos] at hl hu
    rw [stream_cons]
    by_cases he : i = k
    · subst k
      simp only [↓reduceIte,zero_add] at hu
      rw [List.getElem?_append_left (by simpa using hu),List.getElem?_eq_getElem (by simpa using hu)]
      simp [ht]
    · rw [ite_eq_right he] at hl hu
      rw [List.getElem?_append_right (by simp; omega),List.length_replicate]
      exact ih ((List.mem_cons.mp hi).resolve_left he) _ (by omega) (by omega)

theorem even_size {s : List α} (he : ∀ i ∈ s, d i % 2 = 0) : size d s % 2 = 0 := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [size_cons]
    have := ih (fun j hj => he _ (List.mem_cons_of_mem _ hj))
    have := he i (List.mem_cons_self ..)
    omega

theorem even_waste {s : List α} (he : ∀ i ∈ s, d i % 2 = 0) (u : List Bool) :
    waste (stream d t s ++ u) = waste u := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    have hh := he i (List.mem_cons_self ..)
    have hx : d i = 2*(d i/2) := by omega
    rw [stream_cons,List.append_assoc,hx,repeat_even]
    exact ih fun j hj => he _ (List.mem_cons_of_mem _ hj)

theorem odd_size {P : Pairs α} (ho : ∀ i ∈ vertices P, d i % 2 = 1) :
    size d (vertices P) % 2 = 0 := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    obtain ⟨x,y⟩ := p
    have := ho x (by simp)
    have := ho y (by simp)
    have := ih (fun i hi => ho i (by simp [hi]))
    rw [vertices_cons,size_cons,size_cons]
    omega

theorem odd_inner {P : Pairs α} (ho : ∀ i ∈ vertices P, d i % 2 = 1) :
    waste (stream d t (vertices P)) = inner t P := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    obtain ⟨x,y⟩ := p
    have hx : d x = 2*(d x/2)+1 := by have := ho x (by simp); omega
    have hy : d y = 2*(d y/2)+1 := by have := ho y (by simp); omega
    rw [vertices_cons,stream_cons,stream_cons,hx,hy,repeat_odd,List.replicate_succ,
      List.cons_append,waste,repeat_even,ih (fun i hi => ho i (by simp [hi]))]
    simp [inner]

theorem odd_outer {P : Pairs α} (ho : ∀ i ∈ vertices P, d i % 2 = 1) (p : Bool) :
    waste (p :: stream d t (vertices P) ++ [false]) = outer t P p := by
  induction P generalizing p with
  | nil => simp [stream,waste,outer]
  | cons q P ih =>
    obtain ⟨x,y⟩ := q
    have hx : d x = 2*(d x/2)+1 := by have := ho x (by simp); omega
    have hy : d y = 2*(d y/2)+1 := by have := ho y (by simp); omega
    rw [List.cons_append,vertices_cons,stream_cons,stream_cons,List.append_assoc,List.append_assoc,
      hx,hy,List.replicate_succ,List.cons_append,waste,repeat_even,repeat_odd,outer]
    rw [← List.cons_append,ih (fun i hi => ho i (by simp [hi]))]

theorem pos_left {x : α} {s : List α} (hx : x ∈ s) (u : List α) :
    pos d x (s++u) = pos d x s := by
  induction s with
  | nil => contradiction
  | cons i s ih =>
    rw [List.cons_append,pos,pos]
    split
    · rfl
    · next hn => rw [ih ((List.mem_cons.mp hx).resolve_left hn)]

theorem pos_right {x : α} {s : List α} (hx : x ∉ s) (u : List α) :
    pos d x (s++u) = size d s + pos d x u := by
  induction s with
  | nil => simp [size]
  | cons i s ih =>
    simp only [List.mem_cons,not_or] at hx
    rw [List.cons_append,pos,ite_eq_right hx.1,ih hx.2,size_cons,add_assoc]

end DSA.Join.Matchings
