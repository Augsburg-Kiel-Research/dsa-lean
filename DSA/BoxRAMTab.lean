/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMDraft

@[expose] public section

/-!
# Tabulating a new vector

The position is held in register 1. A fixed expression, or a
decision tree of expressions, writes each entry. Expressions may
read any already allocated vector, including one being replaced.
-/
namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
open Exact.VectorSort (Arr)

def put (e : E) := set (reg 0 + E.lit 1 + reg 1) e

def Fills (B : ℕ) (I : Words) (c : Cmd) (t : Mem) (x n : ℕ) :=
  Runs B I c t (write t (t 0+1+t 1) x) n

theorem fill (h : Term B I t e x) (hx : x ≤ B) (hf : Fit e := by decide) :
    Fills B I (put e) t x 1 :=
  (((register (rfl : t 0 = t 0)).add (lit 1)).add (register (rfl : t 1 = t 1))).save h hx
    (by decide) hf

theorem Fills.weaken (h : Fills B I c t x n) (hk : n ≤ k) :
    Fills B I c t x k := Runs.weaken h hk

theorem Fills.branch {p : Guard} {R : Prop} (hp : Checks B I t p R j)
    (hy : R → Fills B I c t x n) (hn : ¬R → Fills B I g t x n) :
    Fills B I (p c g) t x (j+n) := hp c g _ _ hy hn

def draw (size : E) (body : Cmd) := set (.lit 2) size ▷ scan 1 (reg 2) body

def tab (d : ℕ) (size : E) (body : Cmd) :=
  draw size body ▷ commit d

def tabCost (n j : ℕ) := 1+(1+(n*(j+1+1)+1)+3)

structure TabState (m : Mem) (xs : List ℕ) (i : ℕ) (t : Mem) : Prop where
  draft : Draft m t
  cursor : t 1 = i
  size : t 2 = xs.length
  data : ∀ j, j < i → ∀ hj : j < xs.length, t (m 0+1+j) = xs[j]

theorem draw_spec (hs : Space B m n) (hn : xs.length+1 ≤ n) (h : Term B I m e xs.length)
    (step : ∀ i (hi : i < xs.length), ∀ t, ReadOnly m t → t 1 = i → t 2 = xs.length →
      Fills B I c t xs[i] j) (he : Fit e := by decide) :
    ∃ t, Runs B I (draw e c) m t (1+(1+(xs.length*(j+1+1)+1))) ∧
      TabState m xs xs.length t := by
  have hh := hs.room
  have hlo := hs.start
  have hb : xs.length ≤ B := by omega
  let v := write m 2 xs.length
  have hw : Draft m v := (Draft.refl _).temp hs _ (by decide)
  have h₀ : TabState m xs 0 (write v 1 0) :=
    ⟨hw.temp hs _ (by decide),write_eq ..,(write_ne (by decide) _ _).trans (write_eq ..),
      by intro _ hi;omega⟩
  have body (i) (hi : i < xs.length) (t) (ht : TabState m xs i t) :
      ∃ u, Runs B I c t u j ∧ u 1 = i ∧ TabState m xs (i+1) (write u 1 (i+1)) := by
    have hx := step i hi t ht.draft.toReadOnly ht.cursor ht.size
    unfold Fills at hx
    rw [ht.draft.pos,ht.cursor] at hx
    have h₁ := ht.draft.write xs[i] (i:=m 0+1+i)
      (by rw [hs.boundary];omega) (.inr (by omega))
    refine ⟨_,hx,(write_ne (by omega) _ _).trans ht.cursor,⟨h₁.temp hs _ (by decide),write_eq ..,
      (write_ne (by decide) _ _).trans ((write_ne (by omega) _ _).trans ht.size),?_⟩⟩
    intro k hk hk'
    rw [write_ne (by omega)]
    by_cases he : k = i
    · subst k
      exact write_eq ..
    · rw [write_ne (by omega),ht.data _ (by omega) hk']
  obtain ⟨t,ht,hu⟩ := scanning (b:=reg 2) (i:=1) (TabState m xs)
    (fun _ _ _ h => ⟨h.cursor,register h.size⟩) hb body h₀
  exact ⟨t,(h.assign 2 hb he (by decide)).seq ht,hu⟩

theorem tab_spec (h : Term B I m e xs.length)
    (step : ∀ i (hi : i < xs.length), ∀ t, ReadOnly m t → t 1 = i → t 2 = xs.length →
      Fills B I c t xs[i] j)
    (hd : Slot d := by decide) (he : Fit e := by decide) :
    Produces B I (tab d e c) m (tabCost xs.length j) (dest d) (fun u => Vector u d xs) := by
  intro hs
  have hn : xs.length+1 ≤ tabCost xs.length j := by
    have := Nat.le_mul_of_pos_right xs.length (by omega : 0 < j+1+1)
    unfold tabCost
    omega
  obtain ⟨t,ht,hu⟩ := draw_spec hs hn h step he
  obtain ⟨u,hf,hg,hx⟩ := seal_spec (I:=I) hs hu.draft hd hu.size hn
    (fun i hi => hu.data i hi hi)
  have hall := ht.seq hf
  refine ⟨u,hall.weaken ?_,hg,hx⟩
  unfold tabCost;omega

theorem map_spec {f : ℕ → ℕ} (h : Vector m a xs)
    (step : ∀ i (hi : i < xs.length), ∀ t, ReadOnly m t → Term B I t (reg 1) i →
      Term B I t (entry a (reg 1)) xs[i] → Fills B I c t (f xs[i]) j)
    (hd : Slot d := by decide) (he : Fit (length a) := by decide) :
    Produces B I (tab d (length a) c) m (tabCost xs.length j) (dest d)
      (fun u => Vector u d (xs.map f)) := by
  have hv : Term B I m (length a) (xs.map f).length := by rw [List.length_map];exact h.length
  rw [← List.length_map (f:=f) (as:=xs)]
  refine tab_spec hv ?_ hd he
  intro i hi t ht hu _
  rw [List.getElem_map]
  exact step i (by simpa using hi) _ ht (register hu)
    ((ht.vector h).entry (register hu) (by simpa using hi))

end DSA.RAM.UnitHeap
