/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupJournal

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {m n v : Mem} {I : Words}
    {s B i j k l a d r H w : ℕ} {R N : ℕ} {tag : ι ↪ ℕ} {xs rs : List ι}
    {P Q P' Q' : ℕ → Prop} {α β p : ℚ}
open DSA.Machine.Boxing (Item Entry item)
open DSA.Machine.Boxing.Outer (Answer combine)
open DSA.Machine.Tiny.Forest (answer)
variable {Y Z : Answer} {gs : List (List ι)} {f : ι → ℕ}
variable {ys zs : List ℕ} {b : ℕ} {F : ℕ → ℕ} {e : E}

theorem Strip.keep (h : Strip m d ys) (ha : Area P m n)
    (hh : ∀ i < ys.length, ¬P (loc d i)) : Strip n d ys :=
  fun i hi => (ha _ (hh i hi)).trans (h i hi)

theorem Strip.append (h : Strip m d ys) (ht : Transferred m (offset d ys.length) F zs.length n)
    (he : ∀ i (hi : i < zs.length), F i = zs[i]) :
    Strip n d (ys++zs) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hh : i < ys.length
  · rw [List.getElem_append_left hh,ht.area _ ?_]
    · exact h i hh
    · rintro (h|⟨j,_,h⟩) <;> simp only [offset,loc] at h <;> omega
  · rw [List.getElem_append_right (by omega)]
    have hx := ht.exact (i-ys.length) (by omega)
    rw [offset,Nat.add_sub_of_le (by omega : ys.length ≤ i)] at hx
    exact hx.trans (he _ (by omega))

def logArea (d k i : ℕ) := moved (loc d) k i

theorem Strip.move (h : Strip m a ys) (hr : Area (logArea d k) m n)
    (ha : a < 32) (hd : d < 32) (he : a ≠ d) : Strip n a ys :=
  h.keep hr fun _ _ => moved.col hd ha he _ _

def logField (d b r : ℕ) (e : E) := transfer (reg r) (addr d (reg b+reg 51)) e

theorem logField_spec (I : Words) (h : Strip m d ys)
    (hb : m b = ys.length) (hr : m r = zs.length)
    (hb' : b < 128) (hb'' : b ≠ 51) (hr' : r < 128) (hr'' : r ≠ 51)
    (hl : zs.length ≤ B) (hz : ∀ z ∈ zs, z ≤ B)
    (ht : ∀ u, Area (logArea d (ys++zs).length) m u → ∀ i (hi : i < zs.length),
      u 51 = i → Term B I u e zs[i])
    (fr : Fit (reg r) := by decide) (fd : Fit (addr d (reg b+reg 51)) := by decide)
    (fe : Fit e := by decide) :
    ∃ n, Runs B I (logField d b r e) m n (3*zs.length+2) ∧
      Area (logArea d (ys++zs).length) m n ∧ Strip n d (ys++zs) := by
  let G (i : ℕ) := zs[i]?.getD 0
  have he (i : ℕ) (hi : i < zs.length) : G i = zs[i] := by simp [G,hi]
  have hg (i : ℕ) (hi : i < zs.length) : G i ≤ B := by rw [he i hi];exact hz _ (List.getElem_mem hi)
  have ho {u : Mem} (hu : Area (moved (offset d ys.length) zs.length) m u) :
      Area (logArea d (ys++zs).length) m u := by
    refine hu.mono ?_
    rintro j (h|⟨i,hi,h⟩)
    · exact .inl h
    · exact .inr ⟨ys.length+i,by rw [List.length_append];omega,h⟩
  have hd' (u : Mem) (hu : Area (moved (offset d ys.length) zs.length) m u) :
      Term B I u (reg r) zs.length := register (((ho hu) _ (moved.reg _ _ hr' hr'')).trans hr)
  have hw (u : Mem) (hu : Area (moved (offset d ys.length) zs.length) m u)
      (i : ℕ) (hi : i < zs.length) (hj : u 51 = i) :
      Term B I u (addr d (reg b+reg 51)) (offset d ys.length i) ∧ Term B I u e (G i) := by
    have hc := ((ho hu) _ (moved.reg _ _ hb' hb'')).trans hb
    rw [he i hi]
    exact ⟨at_loc ((register hc).add (register hj)) _,ht _ (ho hu) _ hi hj⟩
  obtain ⟨n,hn,hu⟩ := transfer_spec B I _ G (offset.unique d ys.length)
    (by intro j;unfold offset loc;omega) hl hg hd' hw fr fd fe
  exact ⟨n,hn,ho hu.area,h.append hu he⟩

end DSA.RAM.Grouping
