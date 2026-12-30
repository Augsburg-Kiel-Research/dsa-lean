/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.UnitRAMCounts
public import DSA.RAMIteration

@[expose] public section

/-!
# Alternating-strip transcript

Each pair contains a label followed by its strip number. The strip
number advances once per extraction, even if an exhausted cursor has
nothing left. The label table uses one live bit per label.
-/
namespace DSA.RAM.Strips
open Block Box.Fast
open scoped DSA.RAM.Block
variable {k n d i j a b W : ℕ} {xs ys zs : List ℕ} {p q : ℕ → Bool}

abbrev Records := List (ℕ × ℕ)

def label (d : ℕ) (xs : List ℕ) := xs.map fun i => (i,d)
def words (ps : Records) := ps.flatMap fun p => [(p.1:ℤ),(p.2:ℤ)]

def trace (k : ℕ) : ℕ → ℕ → (ℕ → Bool) → List ℕ → List ℕ → Records
  | 0, _, _, _, _ => []
  | n+1, d, p, xs, ys =>
    let v := fetch p k xs
    label d v.chosen ++ trace k n (d+1) (disable v.chosen p) ys v.tail

theorem words_append (ps qs : Records) : words (ps ++ qs) = words ps ++ words qs := by
  simp [words]

theorem words_label (d i : ℕ) (xs : List ℕ) :
    words (label d (i::xs)) = (i:ℤ)::(d:ℤ)::words (label d xs) := rfl

theorem fetch_tail (p : ℕ → Bool) (k : ℕ) (xs : List ℕ) : (fetch p k xs).tail.Sublist xs := by
  induction xs generalizing k with
  | nil => cases k <;> simp [fetch]
  | cons i xs ih =>
    cases k with
    | zero => simp [fetch]
    | succ k =>
      rw [fetch];split
      · exact List.Sublist.cons _ (ih _)
      · exact List.Sublist.cons _ (ih _)

theorem fetch_eq (h : ∀ i ∈ xs, p i = q i) (k : ℕ) : fetch p k xs = fetch q k xs := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons i xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have he := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
      simp only [fetch,h i List.mem_cons_self,he]

theorem fetch_skip (h : i ∉ xs) (p : ℕ → Bool) (k : ℕ) :
    fetch (Function.update p i false) k xs = fetch p k xs :=
  fetch_eq (fun j hj => Function.update_of_ne (show j ≠ i by rintro rfl;exact h hj) _ _) _

variable {A B : Stable ℕ}

theorem trace_perm (h : Paired A B p xs ys) (hl : (ys.filter p).length ≤ k*n) (d : ℕ) :
    ((trace k n d p xs ys).map Prod.fst).Perm (ys.filter p) := by
  induction n generalizing A B d p xs ys with
  | zero =>
    have he : ys.filter p = [] := by simpa using hl
    simp [trace,he]
  | succ n ih =>
    obtain ⟨he,h'⟩ := h.step k
    obtain ⟨ha,_,_,_⟩ := fetch_spec p k xs
    have hp : (xs.filter p).Perm (ys.filter p) := h.left ▸ A.order.perm _
    have hl' : ((fetch p k xs).tail.filter (disable (fetch p k xs).chosen p)).length ≤ k*n := by
      rw [he,List.length_drop,hp.length_eq]
      rw [mul_add,mul_one] at hl
      omega
    rw [trace,List.map_append]
    have hm (l : List ℕ) : (label d l).map Prod.fst = l := by simp [label,Function.comp_def]
    rw [hm]
    apply ((List.Perm.refl _).append (ih h' hl' (d+1))).trans
    rw [he,ha,List.take_append_drop]
    exact hp

theorem trace_range (k n d : ℕ) (p : ℕ → Bool) (xs ys : List ℕ)
    (e : ℕ × ℕ) (h : e ∈ trace k n d p xs ys) : d ≤ e.2 ∧ e.2 < d+n := by
  induction n generalizing d p xs ys with
  | zero => simp [trace] at h
  | succ n ih =>
    rw [trace] at h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      simp
    · have := ih _ _ _ _ h
      omega

def batches (b s : ℕ) : ℕ → ℕ → Stable ℕ → Stable ℕ → Records → List (List ℕ)
  | 0, _, _, _, _ => []
  | n+1, d, A, B, ps =>
    let first := ps.takeWhile fun z => decide (z.2 = d)
    let rest := ps.dropWhile fun z => decide (z.2 = d)
    Box.batches b s (B.order.sort (first.map Prod.fst)) ++ batches b s n (d+1) B A rest

theorem decode (b s n d : ℕ) (A B : Stable ℕ) (p : ℕ → Bool) (xs ys : List ℕ) :
    batches b s n d A B (trace (b*s) n d p xs ys) = (alternate b s n A B p xs ys).boxes := by
  induction n generalizing d A B p xs ys with
  | zero => rfl
  | succ n ih =>
    let v := fetch p (b*s) xs
    let ps := trace (b*s) n (d+1) (disable v.chosen p) ys v.tail
    let f := fun z : ℕ × ℕ => decide (z.2 = d)
    have h₀ : ps.takeWhile f = [] ∧ ps.dropWhile f = ps := by
      have hh (e : ℕ × ℕ) (he : e ∈ ps) : f e = false :=
        decide_eq_false (by have := trace_range _ _ _ _ _ _ _ he;omega)
      generalize ps = rest at hh ⊢
      cases rest with
      | nil => simp
      | cons e l => simp [hh e List.mem_cons_self]
    have split (l : List ℕ) :
        ((label d l ++ ps).takeWhile f).map Prod.fst = l ∧
        (label d l ++ ps).dropWhile f = ps := by
      induction l with
      | nil => simp [label,h₀]
      | cons i l hl =>
        rw [show label d (i::l) = (i,d)::label d l from rfl]
        have hf : f (i,d) = true := by simp [f]
        simp [hf,hl]
    rw [trace,batches,alternate]
    dsimp only
    rw [(split v.chosen).1,(split v.chosen).2,ih]

end DSA.RAM.Strips
