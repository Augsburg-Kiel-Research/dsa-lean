/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMFind

@[expose] public section

/-!
# Dispatch tape and runtime over the caller's heap
-/
namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}
variable {ms : List ℚ}

def routes (X : Instance ℕ) (ms : List ℚ) (xs : List ℕ) :=
  xs.flatMap fun i => [Dispatch.pick X i 1 ms,Dispatch.count X i ms]

theorem routes_length (X : Instance ℕ) (ms : List ℚ) (xs : List ℕ) :
    (routes X ms xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp [routes] at ih ⊢
    omega

theorem routes_eq (X : Instance ℕ) (ms : List ℚ) (xs : List ℕ) :
    words (routes X ms xs) = Dispatch.report X ms xs := by
  simp [routes,words,Dispatch.report,List.map_flatMap]

def routeTape := append (single (E.lit 1 + length 143)) (append (vector 143) (pairs 140))
def routeSize := E.lit 2 * length 140
def route := staged Embed.route 144 routeTape routeSize
def routeCost (W x y : ℕ) := stagedCost routeTape (1+y+2*x) (Dispatch.amount W x y+1)

theorem route_tape_spec (h : Input B W n X l r m)
    (hx : Vector m 140 xs) (hl : Labels n xs) (hp : Vector m 143 (ms.map Dispatch.mark))
    (hm : Dispatch.Ranked W ms) (hs : 1+ms.length+2*xs.length ≤ W) (I : Words) :
    Describes B I m routeTape ((1+ms.length)::(ms.map Dispatch.mark ++ Marks.pairs l r xs)) := by
  have hh : 1+ms.length ≤ B := by have := h.space;omega
  have h₁ := single_spec (I:=I) (m:=m) (fun _ ht => (lit 1).add
    ((ht.vector hp).length.eq (List.length_map _))) hh
  have h₂ : ∀ i ∈ ms.map Dispatch.mark, i ≤ B := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
    exact (hm z hz).2.trans h.space
  exact h₁.append ((hp.describes h₂).append (pairs_spec h hx hl I))

theorem route_spec (h : Input B W n X l r m)
    (hx : Vector m 140 xs) (hl : Labels n xs) (hp : Vector m 143 (ms.map Dispatch.mark))
    (hm : Dispatch.Ranked W ms) (hs : 1+ms.length+2*xs.length ≤ W) (I : Words) :
    Produces B I route m (routeCost W xs.length ms.length) (changes 144)
      (fun t => Vector t 144 (routes X ms xs)) := by
  let tape := (1+ms.length)::(ms.map Dispatch.mark ++ Marks.pairs l r xs)
  have he : tape.length = 1+ms.length+2*xs.length := by
    simp [tape,Marks.pairs_length]
    omega
  have hu : (routes X ms xs).length ≤ Dispatch.amount W xs.length ms.length+1 := by
    rw [routes_length]
    have hw := Strips.two W
    have hh := Nat.mul_le_mul_left (xs.length+1)
      (show 2 ≤ (ms.length+1)*(80*Strips.width W) by rw [Nat.succ_mul];omega)
    unfold Dispatch.amount
    omega
  unfold routeCost
  rw [← he]
  refine staged_spec (route_tape_spec h hx hl hp hm hs I) ?_ hu ?_
  · intro t ht
    rw [routes_length]
    exact (lit 2).mul (ht.vector hx (by decide)).length
  · intro t ht hu
    rw [routes_eq]
    exact Embed.route_spec _ ht (by omega) h.space h.ranked (h.short hl) hm hs

def regionTest (a : ℕ) :=
  branch .equal (entry 144 (E.lit 2 * reg 1)) (reg a)
def gapTest (a : ℕ) :=
  conjunction (branch .equal (entry 144 (E.lit 2 * reg 1)) (.lit 0))
    (branch .equal (entry 144 (E.lit 2 * reg 1 + E.lit 1)) (reg a))

theorem route_first (X : Instance ℕ) (ms : List ℚ) (hi : i < xs.length) :
    (routes X ms xs)[2*i]'(by rw [routes_length];omega) = Dispatch.pick X xs[i] 1 ms := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons z xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hh : i < xs.length := by simpa using hi
      simpa only [routes,List.flatMap_cons,List.cons_append,List.nil_append,
        Nat.mul_succ,List.getElem_cons_succ] using ih hh

theorem route_second (X : Instance ℕ) (ms : List ℚ) (hi : i < xs.length) :
    (routes X ms xs)[2*i+1]'(by rw [routes_length];omega) = Dispatch.count X xs[i] ms := by
  exact pairs_stop (fun i => Dispatch.pick X i 1 ms) (fun i => Dispatch.count X i ms) hi

theorem region_spec (hx : Vector m 140 xs) (hl : ∀ i ∈ xs, i ≤ B)
    (hr : Vector m 144 (routes X ms xs)) (ha : m 145 = k) (I : Words) :
    Produces B I (keep 140 146 (regionTest 145)) m (keepCost xs.length 1) (dest 146)
      (fun t => Vector t 146 (xs.filter fun i => decide (Dispatch.pick X i 1 ms = k))) := by
  refine keep_spec hx hl ?_
  intro i hi t ht hj _
  have he := ((ht.vector hr).entry ((lit 2).mul hj) (by rw [routes_length];omega)).eq
    (route_first X ms hi)
  exact (he.equal (register ((ht.vars 145 (by decide)).trans ha))).congr (by simp)

theorem gap_spec (hx : Vector m 140 xs) (hl : ∀ i ∈ xs, i ≤ B)
    (hr : Vector m 144 (routes X ms xs)) (ha : m 145 = k) (I : Words) :
    Produces B I (keep 140 146 (gapTest 145)) m (keepCost xs.length (1+1)) (dest 146)
      (fun t => Vector t 146 (xs.filter fun i =>
        decide (Dispatch.pick X i 1 ms = 0 ∧ Dispatch.count X i ms = k))) := by
  refine keep_spec hx hl ?_
  intro i hi t ht hj _
  have he := ((ht.vector hr).entry ((lit 2).mul hj) (by rw [routes_length];omega)).eq
    (route_first X ms hi)
  have hf := ((ht.vector hr).entry (((lit 2).mul hj).add (lit 1)) (by rw [routes_length];omega)).eq
    (route_second X ms hi)
  exact ((he.equal (lit 0)).and (hf.equal (register ((ht.vars 145 (by decide)).trans ha)))).congr
    (by simp)

end DSA.RAM.UnitHeap
