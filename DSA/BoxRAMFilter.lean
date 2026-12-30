/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMTab

@[expose] public section

/-!
# Stable filtering of a vector

The selection test may consult the current position and any
existing vector. Only the selected entries move into the output.
-/
namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
open Exact.VectorSort (Arr)
variable {p : ℕ → Bool} {test : Guard}

def push (e : E) := set (reg 0 + E.lit 1 + reg 2) e ▷ inc 2
def keep (a d : ℕ) (g : Guard) :=
  zero 2 ▷ scan 1 (length a) (g (push (entry a (reg 1))) .skip) ▷ commit d
def keepCost (n j : ℕ) := tabCost n (j+2)

def partialResult (p : ℕ → Bool) (xs : List ℕ) (i : ℕ) := (xs.take i).filter p

structure Stage (m : Mem) (xs : List ℕ) (p : ℕ → Bool) (i : ℕ) (t : Mem) : Prop where
  draft : Draft m t
  cursor : t 1 = i
  count : t 2 = (partialResult p xs i).length
  data : Arr t (m 0+1) (partialResult p xs i)

theorem keep_true (hs : Space B m n) (ht : Stage m xs p i t)
    (hi : i < xs.length) (hn : xs.length+1 ≤ n) (hp : p xs[i] = true)
    (he : Term B I t e xs[i]) (hw : xs[i] ≤ B) (hf : Fit e := by decide) :
    ∃ u, Runs B I (push e) t u 2 ∧ u 1 = i ∧ Stage m xs p (i+1) (write u 1 (i+1)) := by
  let ys := partialResult p xs i
  have hh : ys.length ≤ i := (List.length_filter_le _ _).trans (List.length_take_le _ _)
  have heq : partialResult p xs (i+1) = ys ++ [xs[i]] := by
    rw [partialResult,List.take_succ_eq_append_getElem hi,List.filter_append]
    simp [hp,ys,partialResult]
  have h₀ := hs.start
  have hb := hs.room
  let v := write t (m 0+1+ys.length) xs[i]
  have h₁ := (((register (m:=t) (I:=I) ht.draft.pos).add (lit 1)).add (register ht.count)).save
    he hw (by decide) hf
  have hv : v 2 = ys.length := (write_ne (by omega) _ _).trans ht.count
  have h₂ := bump (I:=I) hv (by omega : ys.length < B)
  have hd : Draft m v := ht.draft.write _ (by rw [hs.boundary];omega) (.inr (by omega))
  have hu := hd.temp (i:=2) hs (ys.length+1) (by decide)
  have hall := h₁.seq h₂
  refine ⟨_,hall,(write_ne (by decide) _ _).trans ((write_ne (by omega) _ _).trans ht.cursor),
    ⟨hu.temp hs _ (by decide),write_eq ..,?_,?_⟩⟩
  · rw [heq,List.length_append,List.length_singleton]
    exact (write_ne (by decide) _ _).trans (write_eq ..)
  · rw [heq]
    exact ((ht.data.push _).write _ _ (by omega)).write _ _ (by omega)

theorem keep_false (hs : Space B m n) (ht : Stage m xs p i t)
    (hi : i < xs.length) (hp : ¬ p xs[i] = true) :
    Stage m xs p (i+1) (write t 1 (i+1)) := by
  have heq : partialResult p xs (i+1) = partialResult p xs i := by
    rw [partialResult,List.take_succ_eq_append_getElem hi,List.filter_append]
    simp [hp,partialResult]
  refine ⟨ht.draft.temp hs _ (by decide),write_eq ..,?_,?_⟩
  · rw [heq,write_ne (by decide),ht.count]
  · rw [heq]
    exact ht.data.write _ _ (by have := hs.start;omega)

theorem keep_spec (hx : Vector m a xs) (hw : ∀ i ∈ xs, i ≤ B)
    (step : ∀ i (hi : i < xs.length), ∀ t, ReadOnly m t → Term B I t (reg 1) i →
      Term B I t (entry a (reg 1)) xs[i] → Checks B I t test (p xs[i] = true) j)
    (hd : Slot d := by decide) (hl : Fit (length a) := by decide)
    (hf : Fit (entry a (reg 1)) := by decide) :
    Produces B I (keep a d test) m (keepCost xs.length j) (dest d)
      (fun u => Vector u d (xs.filter p)) := by
  intro hs
  have hn : xs.length+1 ≤ keepCost xs.length j := by
    have := Nat.le_mul_of_pos_right xs.length (by omega : 0 < j+2+1+1)
    unfold keepCost tabCost
    omega
  have hh := hs.room
  have hb : xs.length ≤ B := by omega
  let v := write m 2 0
  have hv : Draft m v := (Draft.refl _).temp hs _ (by decide)
  have h₀ : Stage m xs p 0 (write v 1 0) :=
    ⟨hv.temp hs _ (by decide),write_eq ..,(write_ne (by decide) _ _).trans (write_eq ..),
      by simp [partialResult,Arr]⟩
  have body (i) (hi : i < xs.length) (t) (ht : Stage m xs p i t) :
      ∃ u, Runs B I (test (push (entry a (reg 1))) .skip) t u (j+2) ∧ u 1 = i ∧
        Stage m xs p (i+1) (write u 1 (i+1)) := by
    have he := (ht.draft.toReadOnly.vector hx).entry (I:=I) (B:=B) (register ht.cursor) hi
    have hg := step i hi t ht.draft.toReadOnly (register ht.cursor) he
    by_cases hp : p xs[i] = true
    · obtain ⟨u,h₁,h₂,h₃⟩ := keep_true hs ht hi hn hp he (hw _ (List.getElem_mem _)) hf
      exact ⟨u,hg.use hp h₁,h₂,h₃⟩
    · exact ⟨_,hg.miss hp ((Runs.skip _ _ _).weaken (by decide : 0 ≤ 2)),ht.cursor,
        keep_false hs ht hi hp⟩
  obtain ⟨t,ht,hu⟩ := scanning (b:=length a) (i:=1) (Stage m xs p)
    (fun _ _ _ h => ⟨h.cursor,(h.draft.toReadOnly.vector hx).length⟩) hb body h₀
    (fb:=hl)
  have hlast : partialResult p xs xs.length = xs.filter p := by simp [partialResult]
  have hcount := hu.count
  have hdata := hu.data
  rw [hlast] at hcount hdata
  obtain ⟨u,hf,hg,hx⟩ := seal_spec (I:=I) hs hu.draft hd hcount
    ((Nat.succ_le_succ (List.length_filter_le _ _)).trans hn) hdata
  have hall := ((lit (I:=I) (m:=m) 0).assign 2 (Nat.zero_le B)).seq (ht.seq hf)
  exact ⟨u,hall,hg,hx⟩

end DSA.RAM.UnitHeap
