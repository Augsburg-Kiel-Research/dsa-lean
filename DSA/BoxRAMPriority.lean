/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMColoring

@[expose] public section

/-!
# Cohort priority

Listing each median mark before the two child lists gives the order
in which a job first encounters a mark. The two child ranges cannot
compete for any job left over from the median. Scanning this order
also counts the marks to the left of each arrival and hence identifies
its gap if there is no hit.
-/
namespace DSA.RAM.Dispatch
open Block Box
open Box.Fast (Stable)
open Strips (width narrow two)
open Recover (Store Cmd Reg Base get got get_spec)
open scoped DSA.RAM.Block
variable {n a e j W u k i : ℕ} {l r : ℕ → ℕ} {X : Instance ℕ}
    {xs ys zs : List ℕ} {I : Input} {s t : Store} {ms ls rs : List ℚ} {m : ℚ}

def priority : ℕ → List ℚ → List ℚ
  | 0, _ => []
  | n+1, ms =>
    match ms.drop (ms.length/2) with
    | [] => []
    | m::rs => m :: (priority n (ms.take (ms.length/2)) ++ priority n rs)

theorem priority_perm (h : ms.length < 2^n) : (priority n ms).Perm ms := by
  induction n generalizing ms with
  | zero =>
    have he : ms = [] := by simpa using h
    rw [he];exact List.Perm.refl _
  | succ n ih =>
    rw [priority]
    cases hd : ms.drop (ms.length/2) with
    | nil =>
      have hh := congrArg List.length hd
      simp only [List.length_drop,List.length_nil] at hh
      have he : ms = [] := List.length_eq_zero_iff.mp (by omega)
      exact List.Perm.of_eq he.symm
    | cons m rs =>
      let ls := ms.take (ms.length/2)
      have he : ls ++ m::rs = ms := by unfold ls;rw [← hd,List.take_append_drop]
      have hh := congrArg List.length he
      simp only [List.length_append,List.length_cons] at hh
      have hl : ls.length = ms.length/2 := by simp [ls];omega
      rw [pow_succ] at h
      have hp := (ih (ms:=ls) (by omega)).append (ih (ms:=rs) (by omega))
      exact (hp.cons m).trans (List.perm_middle.symm.trans (List.Perm.of_eq he))

def zero : Cohort ℕ := ⟨[],[]⟩

theorem join_assoc (g h j : Cohort ℕ) :
    (g.join h).join j = g.join (h.join j) := by simp [Cohort.join]

def route (X : Instance ℕ) (b s : ℕ) : List ℚ → List ℕ → Cohort ℕ
  | [], _ => zero
  | m::ms, xs =>
    (cohort X b s (xs.filter (active X m))).join
      (route X b s ms (xs.filter fun i => !(active X m i)))

variable {p q : ℕ → Bool}

theorem swap_filters (p q : ℕ → Bool) (xs : List ℕ) :
    (xs.filter p).filter q = (xs.filter q).filter p := by
  simp only [List.filter_filter,Bool.and_comm]

theorem filter_absorb (h : ∀ i ∈ xs, q i = true → p i = true) :
    (xs.filter p).filter q = xs.filter q := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro i hi
  by_cases hh : q i = true
  · simp [hh,h i hi hh]
  · simp [hh]

theorem route_restrict (b s : ℕ) (h : ∀ m ∈ ms, ∀ i ∈ xs, active X m i = true → p i = true) :
    route X b s ms (xs.filter p) = route X b s ms xs := by
  induction ms generalizing xs with
  | nil => rfl
  | cons m ms ih =>
    rw [route,route,filter_absorb (h m List.mem_cons_self),swap_filters]
    rw [ih (fun u hu i hi => h u (List.mem_cons_of_mem _ hu) i (List.mem_filter.mp hi).1)]

theorem route_split (b s : ℕ)
    (hl : ∀ m ∈ ls, ∀ i ∈ xs, active X m i = true → p i = true)
    (hr : ∀ m ∈ rs, ∀ i ∈ xs, active X m i = true → (!p i) = true) :
    route X b s (ls++rs) xs =
      (route X b s ls (xs.filter p)).join (route X b s rs (xs.filter fun i => !p i)) := by
  induction ls generalizing xs with
  | nil =>
    rw [List.nil_append,route,route_restrict b s hr]
    simp [Cohort.join,zero]
  | cons m ls ih =>
    let f := fun i => !(active X m i)
    have he : (xs.filter f).filter (fun i => !p i) = xs.filter (fun i => !p i) := by
      apply filter_absorb
      intro i hi hp
      by_cases ha : active X m i = true
      · simp [hl m List.mem_cons_self i hi ha] at hp
      · simp [f,ha]
    have hh := ih (xs:=xs.filter f)
      (fun u hu i hi => hl u (List.mem_cons_of_mem _ hu) i (List.mem_filter.mp hi).1)
      (fun u hu i hi => hr u hu i (List.mem_filter.mp hi).1)
    rw [List.cons_append,route,route,filter_absorb (hl m List.mem_cons_self),hh,he,join_assoc,
      swap_filters f p]

theorem route_eq (X : Instance ℕ) (b s : ℕ) (ho : ms.Pairwise (· ≤ ·))
    (h : ms.length < 2^n) (xs : List ℕ) :
    route X b s (priority n ms) xs = balanced X b s n ms xs := by
  induction n generalizing ms xs with
  | zero => rfl
  | succ n ih =>
    rw [priority,balanced]
    cases hd : ms.drop (ms.length/2) with
    | nil => rfl
    | cons m rs =>
      let ls := ms.take (ms.length/2)
      have he : ls ++ m::rs = ms := by unfold ls;rw [← hd,List.take_append_drop]
      have hsort : (ls++m::rs).Pairwise (· ≤ ·) := he.symm ▸ ho
      obtain ⟨hls,hrs,hsep⟩ := List.pairwise_append.mp hsort
      obtain ⟨hmr,hr⟩ := List.pairwise_cons.mp hrs
      have hh := congrArg List.length he
      simp only [List.length_append,List.length_cons] at hh
      have hl : ls.length = ms.length/2 := by simp [ls];omega
      rw [pow_succ] at h
      have hx : ls.length < 2^n := by omega
      have hy : rs.length < 2^n := by omega
      let rest := xs.filter fun i => !(active X m i)
      have ha (u : ℚ) (hu : u ∈ priority n ls) (i : ℕ) (hi : i ∈ rest)
          (hit : active X u i = true) : before X m i = true := by
        have hlm := hsep u ((priority_perm hx).mem_iff.mp hu) m List.mem_cons_self
        have hi' := (List.mem_filter.mp hi).2
        have hit' : X.Active i u := of_decide_eq_true hit
        apply decide_eq_true
        by_contra! hlt
        have hh' : active X m i = true := decide_eq_true ⟨hit'.1.trans hlm,hlt⟩
        simp [hh'] at hi'
      have hb (u : ℚ) (hu : u ∈ priority n rs) (i : ℕ) (_ : i ∈ rest)
          (hit : active X u i = true) : (!before X m i) = true := by
        have hit' : X.Active i u := of_decide_eq_true hit
        have hh' := (hmr u ((priority_perm hy).mem_iff.mp hu)).trans_lt hit'.2
        simp [before,hh'.not_ge]
      dsimp only
      rw [route,route_split b s ha hb,ih hls hx,ih hr hy]

end DSA.RAM.Dispatch
